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

    std::optional <V> Find(const K& key) const
    {
        const auto it = m_lookup.find(key);
        if (it == m_lookup.end())
            {
                return {};
            }
        return it->second;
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

    int Count() const
    {
        return m_items.size();
    }

    void Set(const K& key, const V& value)
    {
        const auto oValue = Find(key);
        if (!oValue.has_value())
            {
                m_items.push_back(value);
            }
        m_lookup[key] = value;
    }

    std::optional<V> Get(const K& key)
    {
        const auto oValue = Find(key);
        if (!oValue.has_value())
            {
                m_misses++;
                return {};
            }

        m_hits++;
        const auto value = *oValue;
        const auto it = find(m_items.cbegin(), m_items.cend(), value);
        m_items.splice(m_items.end(), m_items, it);
        return value;
    }

    bool Add(const K& key, const V& value)
    {
        const auto result = Find(key);
        if (result.has_value())
            {
                return false;
            }

        if (m_items.size() >= m_limit)
            {
//remove the top value.
                const auto cvalue = m_items.front();
                m_items.pop_front();
                m_items.push_back(cvalue);
            }
        else
            {
                m_lookup[key] = value;
                m_items.push_back(value);
            }
        return true;
    }

    void Flush()
    {
        m_items.clear();
        m_lookup.clear();
    }

    bool Remove(const K& key)
    {
        const auto it = m_lookup.find(key);
        if (it == m_lookup.end())
            {
                return false;
            }
        const auto value = it->second;
        m_lookup.erase(it);

        const auto lit = std::find(m_items.cbegin(), m_items.cend(), value);
        m_items.erase(lit);
        return true;
    }

    void Keys(std::vector<std::string>& keysOut) const
    {
        keysOut.clear();
        const auto itEnd = m_lookup.cend();
        for (auto it = m_lookup.cbegin(); it != itEnd; ++it)
            {
                keysOut.push_back(it->first);
            }
    }

    size_t Bytes() const noexcept
    {
        size_t result = 0;

        for (const auto keyIterator:m_lookup)
            {
                result += keyIterator.first.length()+1;
                for (const auto valueIterator:keyIterator.second)
                    {
                        result += valueIterator.first.length()+1;
                        result += valueIterator.second.Bytes();
                    }
            }

        return result;
    }

};
#endif
