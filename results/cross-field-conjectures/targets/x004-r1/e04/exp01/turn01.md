```python
from itertools import permutations
from functools import lru_cache
from collections import deque
import networkx as nx

def scan(m):
    orders = list(permutations(range(m)))
    index = {r: k for k, r in enumerate(orders)}
    bits = [tuple(1 << x for x in r) for r in orders]
    swaps = [tuple(index[r[:j] + (r[j+1], r[j]) + r[j+2:]]
                   for j in range(m-1)) for r in orders]
    full = (1 << m) - 1

    @lru_cache(maxsize=65536)
    def rr(a, b):
        p, q = bits[a], bits[b]
        ia = ib = taken = bundle1 = 0
        for t in range(m):
            if t % 2 == 0:
                while p[ia] & taken:
                    ia += 1
                item = p[ia]
                bundle1 |= item
                ia += 1
            else:
                while q[ib] & taken:
                    ib += 1
                item = q[ib]
                ib += 1
            taken |= item
        return bundle1

    # can[old][new]: some positive utility-gap vector strictly prefers new.
    # All comparisons actually queried are between equal-cardinality bundles.
    prefixes = [(1 << j) - 1 for j in range(1, m)]
    can = [bytes(any((new & p).bit_count() > (old & p).bit_count()
                     for p in prefixes) for new in range(full+1))
           for old in range(full+1)]

    V = E = cyclic_orders = mixed_orders = mixed_sccs = 0
    longest_dag = largest_graph = 0
    examples = []
    for truth2, r in enumerate(orders):
        rankbit = [0]*m
        for j, x in enumerate(r):
            rankbit[x] = 1 << j
        rankmask = [0]
        for bit in rankbit:
            rankmask += [v | bit for v in rankmask]

        root = (0, truth2)
        todo = [root]
        adj = {root: []}
        indeg = {root: 0}
        while todo:
            u = todo.pop()
            a, b = u
            old = rr(a, b)
            tests1 = can[old]
            tests2 = can[rankmask[full ^ old]]
            for i, neighbors in enumerate((swaps[a], swaps[b])):
                for j, w in enumerate(neighbors):
                    v = (w, b) if i == 0 else (a, w)
                    new = rr(*v)
                    if new == old:
                        continue
                    if not (tests1[new] if i == 0 else tests2[rankmask[full ^ new]]):
                        continue
                    if v not in adj:
                        adj[v] = []
                        indeg[v] = 0
                        todo.append(v)
                    adj[u].append((v, i, j))
                    indeg[v] += 1

        V += len(adj)
        E += sum(map(len, adj.values()))
        largest_graph = max(largest_graph, len(adj))
        queue = deque(u for u in adj if indeg[u] == 0)
        depth = dict.fromkeys(adj, 0)
        removed = 0
        while queue:
            u = queue.popleft()
            removed += 1
            for v, _, _ in adj[u]:
                depth[v] = max(depth[v], depth[u] + 1)
                indeg[v] -= 1
                if indeg[v] == 0:
                    queue.append(v)
        if removed == len(adj):
            longest_dag = max(longest_dag, max(depth.values()))
            continue

        cyclic_orders += 1
        g = nx.DiGraph()
        g.add_edges_from((u, v) for u, edges in adj.items() for v, _, _ in edges)
        mixed_here = False
        for s in nx.strongly_connected_components(g):
            if len(s) < 2:
                continue
            movers = {i for u in s for v, i, _ in adj[u] if v in s}
            if len(movers) == 2:
                mixed_here = True
                mixed_sccs += 1
                if len(examples) < 3:
                    examples.append((r, len(s), len(adj)))
        mixed_orders += mixed_here

    print(dict(core=m, truthful_orders=len(orders), vertices=V, edges=E,
               largest_graph=largest_graph, longest_path_among_DAGs=longest_dag,
               orders_with_loop=cyclic_orders, orders_with_mixed_SCC=mixed_orders,
               mixed_SCCs=mixed_sccs, example_truth2_SCCsize_graphsize=examples),
          flush=True)
    rr.cache_clear()

for m in range(4, 9):
    scan(m)
```
