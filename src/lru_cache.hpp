/*
* Written by Tyler Littlefield.
*/
#ifndef LRU_CACHE_HPP
#define LRU_CACHE_HPP
#include <algorithm>
#include <list>
#include <optional>
#include <string>
#include <unordered_map>

template <typename K, typename V>
class LRUCache
{
private:
    int m_limit;
    int m_hits;
    int m_misses;

    std::list<V> m_items;
    std::unordered_map<K,V> m_lookup;

    /*
    * used to return a K,V pair when found.
    */
    struct Pair
    {
    private:
        Pair( const Pair&)
        {
        }

        Pair& operator=(const Pair& )
        {
        }

    public:
        Pair(const K& k, const V& v):
            key(k), value(v)
        {
        }

        K key;
        V value;
    };

    std::optional <Pair> Find(const K& key) const
    {
        const auto it = m_lookup.find(key);
        if (it == m_lookup.end())
            {
                return {};
            }
        return Pair(it->first, it->second);
    }

public:
    LRUCache(int limit):
        m_limit(limit), m_hits(0), m_misses(0)
    {
    }

    int Hits() const
    {
        return m_hits;
    }

    int Misses() const
    {
        return m_misses;
    }

    int Limit() const
    {
        return m_limit;
    }

    std::optional<V> Get(const K& key)
    {
        const auto p = Find(key);
        if (!p.has_value())
            {
                m_misses++;
                return {};
            }

        m_hits++;
        const auto value = p->value;
        const auto it = find(m_items.cbegin(), m_items.cend(), value);
        m_items.splice(m_items.end(), m_items, it);
        return value;
    }

    int Count() const
    {
        return m_items.size();
    }

    void Add(const K& key, const V& value)
    {
        if (m_items.size() >= m_limit)
            {
//remove the top value.
                const auto cvalue = m_items.front();
                m_items.pop_front();
                const auto it = find_if(m_lookup.cbegin(), m_lookup.cend(), [&cvalue](auto&& p)
                {
                    return p.second == cvalue;
                });
                m_lookup.erase(it);
            }
        m_lookup[key] = value;
        m_items.push_back(value);
    }
};
#endif
