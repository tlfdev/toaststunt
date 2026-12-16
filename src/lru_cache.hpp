/*
* Written by Tyler Littlefield.
*/
#ifndef LRU_CACHE_HPP
#define LRU_CACHE_HPP
#include <cstddef>
#include <iterator>
#include <list>
#include <optional>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

template <typename K, typename V>
class LRUCache
{
private:
    typedef std::list<std::pair<K, V>> ItemList;

    int m_limit;
    int m_hits;
    int m_misses;

    /*
    * Items are kept in order of use: the front is the least recently used, the back is the most recently used.
    * The lookup table maps each key to its position in the list, so finding, moving and removing an item never has to search the list.
    */
    ItemList m_items;
    std::unordered_map<K, typename ItemList::iterator> m_lookup;

    void Touch(typename ItemList::iterator it)
    {
        m_items.splice(m_items.end(), m_items, it);
    }

    void Insert(const K& key, const V& value)
    {
        while (!m_items.empty() && m_items.size() >= static_cast<size_t>(m_limit))
            {
//evict the least recently used item.
                m_lookup.erase(m_items.front().first);
                m_items.pop_front();
            }

        m_items.emplace_back(key, value);
        m_lookup[key] = std::prev(m_items.end());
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
        const auto it = m_lookup.find(key);
        if (it == m_lookup.end())
            {
                Insert(key, value);
                return;
            }

        it->second->second = value;
        Touch(it->second);
    }

    std::optional<V> Get(const K& key)
    {
        const auto it = m_lookup.find(key);
        if (it == m_lookup.end())
            {
                m_misses++;
                return {};
            }

        m_hits++;
        Touch(it->second);
        return it->second->second;
    }

    bool Add(const K& key, const V& value)
    {
        if (m_lookup.find(key) != m_lookup.end())
            {
                return false;
            }

        Insert(key, value);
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

        m_items.erase(it->second);
        m_lookup.erase(it);
        return true;
    }

    void Keys(std::vector<std::string>& keysOut) const
    {
        keysOut.clear();
        for (const auto& item:m_items)
            {
                keysOut.push_back(item.first);
            }
    }

    size_t Bytes() const noexcept
    {
        size_t result = 0;

        for (const auto& item:m_items)
            {
                result += item.first.length()+1;
                for (const auto& value:item.second)
                    {
                        result += value.first.length()+1;
                        result += value.second.Bytes();
                    }
            }

        return result;
    }

};
#endif
