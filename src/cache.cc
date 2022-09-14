/*
*Cache interface to enable LRU cache pools.
*/
#include <cstring>
#include <cstdlib>

#include <algorithm>
#include <memory>
#include <optional>
#include <queue>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

#include "config.h"
#include "functions.h"
#include "list.h"
#include "map.h"
#include "storage.h"
#include "structures.h"
#include "utils.h"
#include "lru_cache.hpp"

using namespace std;

const static char ns_sep = '\\';

static void TokenizeString(const string &str, vector<string> &tokens, const char& del)
{
    string::size_type lpos=str.find_first_not_of(del,0);
    string::size_type pos=str.find_first_of(del,lpos);
    if (pos == string::npos)
        {
            tokens.push_back(str);
            return;
        }
//our loop for tokenizing:
    while ((string::npos!=pos)||(string::npos!=lpos))
        {
            tokens.push_back(str.substr(lpos,(pos-lpos)));
            lpos=str.find_first_not_of(del,pos);
            pos=str.find_first_of(del,lpos);
        }
}

/*
*We need these values to store in cache.
* They are essentially simplified Var types.
*/
enum class CacheVarType {String, Integer, Obj, Decimal, Boolean};
struct CacheVar
{
    CacheVarType type;
    union
    {
        Objid o;
        double d;
        Num i;
        bool b;
    } v;
    string s;

    explicit CacheVar(const string& str)
    {
        s = str;
        type = CacheVarType::String;
    }

    /*
    * Num and Objid are equal, so we need to have a way to know if this is an object.
    */
    CacheVar(Num i, bool object = false)
    {
        if (!object)
            {
                v.i = i;
                type = CacheVarType::Integer;
            }
        else
            {
                v.o = i;
                type = CacheVarType::Obj;
            }
    }

    explicit CacheVar(double d)
    {
        v.d = d;
        type = CacheVarType::Decimal;
    }

    explicit CacheVar(bool b)
    {
        v.b = b;
        type = CacheVarType::Boolean;
    }

    ~CacheVar() = default;

    CacheVarType GetType() const
    {
        return type;
    }

    bool operator == (const CacheVar& rhs) const
    {
        if (type != rhs.type)
            return false;
        switch(type)
            {
            case CacheVarType::String:
                return s == rhs.s;
            case CacheVarType::Integer:
                return v.i == rhs.v.i;
            case CacheVarType::Obj:
                return v.o == rhs.v.o;
            case CacheVarType::Decimal:
                return v.d == rhs.v.d;
            case CacheVarType::Boolean:
                return v.b == rhs.v.b;
            default:
                return false;
            }
    }

//empty cache var.
    CacheVar()
    {
        type = CacheVarType::Integer;
        v.i = 0;
    }

    CacheVar(const CacheVar& val)
    {
        type = val.type;
        switch(val.type)
            {
            case CacheVarType::String:
                s = val.s;
                break;
            case CacheVarType::Integer:
                v.i = val.v.i;
                break;
            case CacheVarType::Obj:
                v.o = val.v.o;
                break;
            case CacheVarType::Decimal:
                v.d = val.v.d;
                break;
            case CacheVarType::Boolean:
                v.b = val.v.b;
                break;
            }
    }

    size_t Bytes() const noexcept
    {
        size_t result = sizeof(type);
        switch(type)
            {
            case CacheVarType::String:
                result += s.length()+1;
                break;
            case CacheVarType::Integer:
                result += sizeof(v.i);
                break;
            case CacheVarType::Obj:
                result += sizeof(v.o);
                break;
            case CacheVarType::Decimal:
                result += sizeof(v.d);
                break;
            case CacheVarType::Boolean:
                result += sizeof(v.b);
                break;
            default:
                break;
            }
        return result;
    }
};

typedef unordered_map<string, CacheVar> CacheMap;
typedef LRUCache<string, CacheMap> CacheType;
typedef shared_ptr<CacheType> shared_pool_ptr;
static unordered_map<string, shared_pool_ptr> pools;

static const Var name_key = str_dup_to_var("name");
static const Var hits_key = str_dup_to_var("hits");
static const Var misses_key = str_dup_to_var("misses");
static const Var limit_key = str_dup_to_var("limit");
static const Var count_key = str_dup_to_var("count");
static const Var bytes_key = str_dup_to_var("bytes");

static bool PoolExists(const string& name)
{
    return (pools.find(name) == pools.end() ? false : true);
}

static bool create_pool(const string& name, int limit)
{
    if (PoolExists(name))
        return false;

    auto pool = make_shared<CacheType>(limit);
    pools[name] = pool;
    return true;
}

static void pool_destroy(const string& name)
{
    pools.erase(name);
}

static package
bf_cache_create_pool(Var arglist, Byte next, void *vdata, Objid progr)
{
    if (!is_wizard(progr))
        {
            free_var(arglist);
            return make_error_pack(E_PERM);
        }

    if (memo_strlen(arglist.v.list[1].v.str) == 0)
        {
            free_var(arglist);
            return make_error_pack(E_INVARG);
        }
    if (arglist.v.list[2].v.num < 5)
        {
            free_var(arglist);
            return make_error_pack(E_INVARG);
        }

    const string name = arglist.v.list[1].v.str;
    const int limit = arglist.v.list[2].v.num;
    free_var(arglist);

    const auto result = create_pool(name, limit);
    return make_var_pack(Var::new_int(result?1:0));
}

static Var pool_stats(const string& name, const shared_pool_ptr& value)
{
    Var data = new_map();
    data =mapinsert(data, var_ref(name_key), Var::new_string(name.c_str()));
    data = mapinsert(data, var_ref(limit_key), Var::new_int(value->Limit()));
    data = mapinsert(data, var_ref(hits_key), Var::new_int(value->Hits()));
    data = mapinsert(data, var_ref(misses_key), Var::new_int(value->Misses()));
    data=mapinsert(data, var_ref(count_key), Var::new_int(value->Count()));
    data=mapinsert(data, var_ref(bytes_key), Var::new_int(value->Bytes()));
    return data;
}

static package
bf_cache_stats(Var arglist, Byte next, void *vdata, Objid progr)
{
    const int nargs = arglist.v.list[0].v.num;
    if (!is_wizard(progr))
        {
            free_var(arglist);
            return make_error_pack(E_PERM);
        }
    const auto pool = (nargs == 1? string(arglist.v.list[1].v.str) : "");
    free_var(arglist);

    if (nargs)
        {
//a pool name was provided, return it or raise E_INVARG.
            const auto itEnd = pools.cend();
            for (auto it = pools.cbegin(); it != itEnd; ++it)
                {
                    if (pool == it->first)
                        {
                            return make_var_pack(pool_stats(it->first, it->second));
                        }
                }
            return make_error_pack(E_INVARG);
        }

    const auto count = pools.size();
    Var results = new_list(count);
    if (!count)
        {
            return make_var_pack(results);
        }
    int placeholder = 1;
    const auto itEnd = pools.cend();
    for (auto it = pools.cbegin(); it != itEnd; ++it, ++placeholder)
        {
            auto data = pool_stats(it->first, it->second);
            results.v.list[placeholder] = data;
        }
    return make_var_pack(results);
}

/*
*Convert a cache var type to moo Var
*/
static optional<Var> CacheVarToMoo(const CacheVar& value)
{
    const auto type = value.GetType();
    switch(type)
        {
        case CacheVarType::String:
            return Var::new_string(value.s.c_str());
        case CacheVarType::Integer:
            return Var::new_int(value.v.i);
        case CacheVarType::Obj:
            return Var::new_obj(value.v.o);
        case CacheVarType::Decimal:
            return Var::new_float(value.v.d);
        case CacheVarType::Boolean:
            return Var::new_bool(value.v.b);
        default:
            return {};
        }
}

/*
*When we're deconstructing our memory cache map, we might have keys like foo__bar, assuming __ is the ns separator.
* In this case, we need to pull apart the nested maps.
* The key at the end is the final var key, and all the data in the vector are the nested maps leading up to that key.
*/
struct NamespaceData
{
    vector<string> keys;
    string key;
};

NamespaceData ConstructNamespaceDataFromKey(const string& value)
{
    NamespaceData nsdata;
    TokenizeString(value, nsdata.keys, ns_sep);
//if there are multiple tokens, we simply remove the last element and set it as the eventual key.
//Otherwise we set the only key as the key, leaving the keys vector empty.
    nsdata.key = nsdata.keys.back();
    nsdata.keys.pop_back();
    return nsdata;
}

/*
*we need to create queue data to hold the key name, and the length of each key.
*/
struct QueueData
{
    string key;
    unsigned int keylength;
    QueueData(const string& k, int l):
        key(k), keylength(l)
    {
    }
};

/*
*QueueData comparison functor
*/
struct QueueDataComparison
{
    bool operator ()(const QueueData& l, const QueueData& r) const
    {
        return l.keylength < r.keylength;
    }
};
typedef priority_queue<QueueData, vector<QueueData>, QueueDataComparison> pqdata;

/*
*Convert a map of CacheVars to a map of actual vars.
*/
static Var CacheToMoo(CacheMap data)
{
    pqdata nsqueue;
    for (const auto& item: data)
        {
            nsqueue.push(QueueData(item.first, count(item.first.cbegin(), item.first.cend(), ns_sep)));
        }
    if (nsqueue.empty())
        {
            return new_map();
        }

    unordered_map<string, Var> maps;
    Var topmap = new_map();
    while (!nsqueue.empty())
        {
            const auto top = nsqueue.top();
            nsqueue.pop();
            const auto mooValue = CacheVarToMoo(data[top.key]);
            if (!mooValue.has_value())
                continue;

            const auto nsdata = ConstructNamespaceDataFromKey(top.key);
            if (top.keylength == 0)
                {
//no nested map.
                    topmap = mapinsert(topmap, str_dup_to_var(nsdata.key.c_str()), *mooValue);
                }
            else
                {
                    const auto mapname = nsdata.keys.back();
//assume you can only have one nested map.
//if the map doesn't exist in our table, we need to make it.
                    const auto position = maps.find(mapname);
                    if (position == maps.end())
                        {
                            maps[mapname] = new_map();
                        }
                    maps[mapname] = mapinsert(maps[mapname], str_dup_to_var(nsdata.key.c_str()), *mooValue);
                }
        }
//add any possible nested maps that were created (if they aren't empty) to our top map.
    for (const auto& it:maps)
        {
            if (maplength(it.second) != 0)
                {
                    topmap = mapinsert(topmap, str_dup_to_var(it.first.c_str()), it.second);
                }
            else
                {
                    free_var(it.second);
                }
        }
    return topmap;
}

static CacheVar MooToCacheVar(const Var& v)
{
    switch(v.type)
        {
        case TYPE_INT:
            return CacheVar(v.v.num);
        case TYPE_OBJ:
            return CacheVar(v.v.obj, true);
        case TYPE_BOOL:
            return CacheVar(v.v.truth);
        case TYPE_STR:
            return CacheVar(string(v.v.str));
        case TYPE_FLOAT:
            return CacheVar(v.v.fnum);
        default: //we should never get here.
            return CacheVar();
        }
}

static package
bf_cache_get(Var arglist, Byte next, void *vdata, Objid progr)
{
    if (!is_wizard(progr))
        {
            free_var(arglist);
            return make_error_pack(E_PERM);
        }

    if (!memo_strlen(arglist.v.list[1].v.str) || !memo_strlen(arglist.v.list[2].v.str))
        {
            free_var(arglist);
            return make_error_pack(E_INVARG);
        }

    const auto pool = string(arglist.v.list[1].v.str);
    const auto key = string(arglist.v.list[2].v.str);
    free_var(arglist);
    if (!PoolExists(pool))
        {
            return make_error_pack(E_RANGE);
        }
    const auto result = pools[pool]->Get(key);
    if (!result.has_value())
        {
            return make_error_pack(E_RANGE);
        }

    return make_var_pack(CacheToMoo(*result));
}

/*
*When we set the cache values, we need to verify that they are valid. Otherwise we don't need to construct a cache map.
* For now, this means a double loop through the map. This can potentially be simplified in future.
*/
static int do_map_typechecks(const Var& key, const Var& value, void *data, int first)
{
    if (key.type != TYPE_STR)
        {
            return 1;
        }

    if (value.type == TYPE_MAP)
        {
            const auto mapcheck = mapforeach(value, do_map_typechecks, nullptr);
            if (mapcheck)
                {
                    return mapcheck;
                }
        }

    switch(value.type)
        {
        case TYPE_INT:
        case TYPE_OBJ:
        case TYPE_BOOL:
        case TYPE_STR:
        case TYPE_FLOAT:
        case TYPE_MAP:
            return 0;
        default:
            return 1;
        }
}

/*
*If we have maps in maps, the easiest way to condense them is to prepend the map key and store everything in one larger map.
* We can unpack them later.
* This structure is used to send data in the mapforeach that tracks all of our states as we descend (if we descend)
*/
struct ConvertData
{
    vector<string> keys;
    CacheMap map;
};

string construct_namespace_key(const string& key, const vector<string>& keys)
{
    if (keys.empty())
        {
            return key;
        }

    stringstream st;
    for (const auto& ns:keys)
        {
            st << ns << ns_sep;
        }
    st << key;
    return st.str();
}

static int do_map_conversion(const Var& key, const Var& value, void *data, int first)
{
    ConvertData* cdata = static_cast<ConvertData*>(data);
    string cacheKey = construct_namespace_key(string(key.v.str), cdata->keys);
    if (count(cacheKey.cbegin(), cacheKey.cend(), ns_sep) > 1)
        {
            return 1;
        }

    if (value.type == TYPE_MAP)
        {
            cdata->keys.push_back(cacheKey);
            mapforeach(value, do_map_conversion, static_cast<void*>(cdata));
            cdata->keys.pop_back();
            return 0;
        }

    cdata->map[cacheKey] = MooToCacheVar(value);
    return 0;
}

/*
*Convert a map of  moo Vars to a map of cache vars.
*/
static CacheMap MooToCache(const Var& data)
{
    ConvertData cdata;
    mapforeach(data, do_map_conversion, static_cast<void*>(&cdata));
    return cdata.map;
}

static package
bf_cache_set(Var arglist, Byte next, void *vdata, Objid progr)
{
    if (!is_wizard(progr))
        {
            free_var(arglist);
            return make_error_pack(E_PERM);
        }

    if (!memo_strlen(arglist.v.list[1].v.str) || !memo_strlen(arglist.v.list[2].v.str))
        {
            free_var(arglist);
            return make_error_pack(E_INVARG);
        }

    const auto pool = string(arglist.v.list[1].v.str);

    const auto key = string(arglist.v.list[2].v.str);
    if (count(key.cbegin(), key.cend(), ns_sep) > 0)
        {
            free_var(arglist);
            return make_error_pack(E_INVARG);
        }

    const auto mapcheck = mapforeach(arglist.v.list[3], do_map_typechecks, nullptr);
    if (mapcheck)
        {
            free_var(arglist);
            return make_error_pack(E_TYPE);
        }
    const auto mapValue = MooToCache(arglist.v.list[3]);
    free_var(arglist);
    if (!PoolExists(pool))
        {
            return make_error_pack(E_RANGE);
        }
    pools[pool]->Set(key, mapValue);
    return make_var_pack(Var::new_int(1));
}

static package
bf_cache_pools(Var arglist, Byte next, void *vdata, Objid progr)
{
    if (!is_wizard(progr))
        {
            free_var(arglist);
            return make_error_pack(E_PERM);
        }

    free_var(arglist);

    const auto count = pools.size();
    Var results = new_list(count);
    if (!count)
        {
            return make_var_pack(results);
        }

    int placeholder = 1;
    const auto itEnd = pools.cend();
    for (auto it = pools.cbegin(); it != itEnd; ++it, ++placeholder)
        {
            results.v.list[placeholder] = str_dup_to_var(it->first.c_str());
        }

    return make_var_pack(results);
}

static package
bf_cache_flush(Var arglist, Byte next, void *vdata, Objid progr)
{
    if (!is_wizard(progr))
        {
            free_var(arglist);
            return make_error_pack(E_PERM);
        }

    if (!memo_strlen(arglist.v.list[1].v.str))
        {
            free_var(arglist);
            return make_error_pack(E_INVARG);
        }

    const auto pool = string(arglist.v.list[1].v.str);
    free_var(arglist);

    if (!PoolExists(pool))
        {
            return make_error_pack(E_INVARG);
        }

    pools[pool]->Flush();
    return make_var_pack(Var::new_int(1));
}

static package
bf_cache_remove(Var arglist, Byte next, void *vdata, Objid progr)
{
    if (!is_wizard(progr))
        {
            free_var(arglist);
            return make_error_pack(E_PERM);
        }

    if (!memo_strlen(arglist.v.list[1].v.str) || !memo_strlen(arglist.v.list[2].v.str))
        {
            free_var(arglist);
            return make_error_pack(E_INVARG);
        }

    const auto pool = string(arglist.v.list[1].v.str);
    if (!PoolExists(pool))
        {
            free_var(arglist);
            return make_error_pack(E_INVARG);
        }

    const auto key = string(arglist.v.list[2].v.str);
    free_var(arglist);
    const auto result = pools[pool]->Remove(key);
    return make_var_pack(Var::new_int(result?1:0));
}

static package
bf_cache_keys(Var arglist, Byte next, void *vdata, Objid progr)
{
    if (!is_wizard(progr))
        {
            free_var(arglist);
            return make_error_pack(E_PERM);
        }

    if (!memo_strlen(arglist.v.list[1].v.str))
        {
            free_var(arglist);
            return make_error_pack(E_INVARG);
        }

    const auto pool = string(arglist.v.list[1].v.str);
    if (!PoolExists(pool))
        {
            free_var(arglist);
            return make_error_pack(E_INVARG);
        }
    free_var(arglist);

    vector<string> keys;
    pools[pool]->Keys(keys);
    const auto itEnd = keys.cend();
    auto result = new_list(keys.size());
    int i = 1;
    for (auto it = keys.cbegin(); it < itEnd; ++it, ++i)
        {
            result.v.list[i] = str_dup_to_var((*it).c_str());
        }

    return make_var_pack(result);
}

static package
bf_cache_destroy(Var arglist, Byte next, void *vdata, Objid progr)
{
    if (!is_wizard(progr))
        {
            free_var(arglist);
            return make_error_pack(E_PERM);
        }

    if (!memo_strlen(arglist.v.list[1].v.str))
        {
            free_var(arglist);
            return make_error_pack(E_INVARG);
        }

    const auto pool = string(arglist.v.list[1].v.str);
    if (!PoolExists(pool))
        {
            free_var(arglist);
            return make_error_pack(E_INVARG);
        }

    pool_destroy(pool);
    return no_var_pack();
}


void register_lru_cache()
{
    register_function("cache_create", 2, 2, bf_cache_create_pool, TYPE_STR, TYPE_INT);
    register_function("cache_stats", 0, 1, bf_cache_stats, TYPE_STR);
    register_function("cache_get", 2, 2, bf_cache_get, TYPE_STR, TYPE_STR);
    register_function("cache_set", 3, 3, bf_cache_set, TYPE_STR, TYPE_STR, TYPE_MAP);
    register_function("cache_pools", 0, 0, bf_cache_pools);
    register_function("cache_flush", 1, 1, bf_cache_flush, TYPE_STR);
    register_function("cache_remove", 2, 2, bf_cache_remove, TYPE_STR, TYPE_STR);
    register_function("cache_keys", 1, 1, bf_cache_keys, TYPE_STR);
    register_function("cache_destroy", 1, 1, bf_cache_destroy, TYPE_STR);
}
