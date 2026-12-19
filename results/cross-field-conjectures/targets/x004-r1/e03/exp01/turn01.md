```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import factorial
from time import monotonic

started = monotonic()

def search(m):
    truth1 = tuple(1 << j for j in range(m))
    full = (1 << m) - 1
    pieces = [tuple(x for x in truth1 if x & s) for s in range(full + 1)]
    # dom[s] has bit t set iff bundle t strictly dominates s in true-rank coordinates.
    dom = [sum(1 << t for t, u in enumerate(pieces)
               if len(u) == len(v) and t != s and all(x <= y for x, y in zip(u, v)))
           for s, v in enumerate(pieces)]

    @lru_cache(maxsize=8192)
    def neighbors(a):
        return tuple(a[:j] + (a[j+1], a[j]) + a[j+2:] for j in range(m-1))

    @lru_cache(maxsize=65536)
    def rr1(a, b):
        used = won = j = k = 0
        for _ in range(m // 2):
            while a[j] & used:
                j += 1
            won |= a[j]
            used |= a[j]
            j += 1
            while b[k] & used:
                k += 1
            used |= b[k]
            k += 1
        return won | (full ^ used) if m % 2 else won

    total_v = total_e = cyclic_orders = 0
    longest = -1
    scc_sizes = Counter()
    for qi, truth2 in enumerate(permutations(truth1)):
        rankbit = dict(zip(truth2, truth1))
        translated = {}
        def in_rank2(s):
            if s not in translated:
                translated[s] = sum(map(rankbit.__getitem__, pieces[s]))
            return translated[s]

        root = (truth1, truth2)
        states, ids, indeg, graph = [root], {root: 0}, [0], []
        for a, b in states:
            old = rr1(a, b)
            arcs = []
            for side in (0, 1):
                if side == 0:
                    reports = neighbors(a)
                    stay = old
                    outcomes = [rr1(c, b) for c in reports]
                else:
                    reports = neighbors(b)
                    stay = in_rank2(full ^ old)
                    outcomes = [in_rank2(full ^ rr1(a, c)) for c in reports]
                distinct = set(outcomes)
                distinct.add(stay)
                if len(distinct) == 1:
                    continue
                available = sum(1 << x for x in distinct)
                keep = {x for x in distinct if x != stay and not (dom[x] & available)}
                for c, x in zip(reports, outcomes):
                    if x not in keep:
                        continue
                    target = (c, b) if side == 0 else (a, c)
                    w = ids.get(target)
                    if w is None:
                        w = ids[target] = len(states)
                        states.append(target)
                        indeg.append(0)
                    arcs.append(w)
                    indeg[w] += 1
            graph.append(arcs)

        total_v += len(states)
        total_e += sum(map(len, graph))
        queue = [v for v, d in enumerate(indeg) if not d]
        depth = [0] * len(states)
        for v in queue:
            for w in graph[v]:
                depth[w] = max(depth[w], depth[v] + 1)
                indeg[w] -= 1
                if indeg[w] == 0:
                    queue.append(w)
        if len(queue) == len(states):
            if max(depth) > longest:
                longest = max(depth)
                longest_qi = qi
        else:
            import networkx as nx
            G = nx.DiGraph()
            G.add_nodes_from(range(len(states)))
            G.add_edges_from((v, w) for v, arcs in enumerate(graph) for w in arcs)
            loops = [c for c in nx.strongly_connected_components(G)
                     if len(c) > 1 or any(G.has_edge(v, v) for v in c)]
            assert loops
            cyclic_orders += 1
            scc_sizes.update(map(len, loops))
            if cyclic_orders <= 16:
                print("CYCLIC", m, "lex_index_0based", qi, "truth2_1based",
                      tuple(x.bit_length() for x in truth2),
                      "SCC_sizes", sorted(map(len, loops)), flush=True)

        if (qi + 1) % 512 == 0 and monotonic() - started > 255:
            break

    count = qi + 1
    print(dict(m=m, exhaustive=count == factorial(m), orders=count,
               vertices=total_v, edges=total_e, cyclic_orders=cyclic_orders,
               cyclic_SCC_size_histogram=dict(sorted(scc_sizes.items())),
               longest_path_in_acyclic_graphs=longest,
               first_lex_index_attaining_longest=longest_qi), flush=True)
    rr1.cache_clear()
    neighbors.cache_clear()
    if m == 7:
        assert (count, total_v, total_e, cyclic_orders, longest) == (5040, 15618, 11587, 0, 15)
    return count == factorial(m) and not cyclic_orders

for m in (7, 8, 9):
    if not search(m):
        break
```
