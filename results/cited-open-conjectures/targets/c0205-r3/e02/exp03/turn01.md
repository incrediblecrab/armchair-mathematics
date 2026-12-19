```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import networkx as nx
import numpy as np

def cubic_bases():
    # Close under two-edge switches, allowing disconnected intermediate graphs.
    # An invariant buckets candidates; only exact isomorphism discards one.
    n = 12
    seen = set()
    buckets = defaultdict(list)
    reps = []

    def insert(edges):
        edges = tuple(sorted(tuple(sorted(e)) for e in edges))
        if edges in seen:
            return
        seen.add(edges)
        A = np.zeros((n, n), dtype=np.int32)
        i, j = zip(*edges)
        A[i, j] = A[j, i] = 1
        A3 = A @ A @ A
        A6 = A3 @ A3
        labels = [r.tobytes() for r in np.sort(4096*A6 + A6 @ A, axis=1)]
        key = tuple(sorted(labels))
        H = nx.Graph()
        H.add_nodes_from((v, {"sig": labels[v]}) for v in range(n))
        H.add_edges_from(edges)
        for G in buckets[key]:
            if nx.is_isomorphic(G, H, node_match=lambda x, y: x["sig"] == y["sig"]):
                return
        buckets[key].append(H)
        reps.append((H, edges))

    insert(nx.circular_ladder_graph(6).edges())
    for _, edges in reps:  # Python visits newly appended representatives too.
        E = set(edges)
        for e, f in combinations(edges, 2):
            a, b = e
            c, d = f
            if len({a,b,c,d}) != 4:
                continue
            for x, y in (((a,c),(b,d)), ((a,d),(b,c))):
                x, y = tuple(sorted(x)), tuple(sorted(y))
                if x not in E and y not in E:
                    insert((E - {e,f}) | {x,y})
    connected = [G for G, _ in reps if nx.is_connected(G)]
    print("switch closure:", len(reps), "simple cubic classes;", len(connected),
          "connected", flush=True)
    assert len(connected) == 85
    return connected

N = 18
ALL = (1 << N) - 1
deletions = [(s, sum(1 << v for v in S))
             for s in range(4) for S in combinations(range(N), s)]
assert len(deletions) == 988

def screen(G):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    adj = [sum(1 << j for j, f in enumerate(E) if j != i and not set(e).isdisjoint(f))
           for i, e in enumerate(E)]
    assert len(E) == N and all(m.bit_count() == 4 for m in adj)
    marked = [0]*N
    distinct_cuts = 0
    split_counts = [0]*4
    for s, S in deletions:
        alive = ALL ^ S
        left = alive
        components = []
        while left:
            front = left & -left
            left ^= front
            comp = front
            while front:
                b = front & -front
                front ^= b
                new = adj[b.bit_length()-1] & left
                left ^= new
                front |= new
                comp |= new
            components.append(comp)
        if len(components) == 1:
            continue
        split_counts[s] += 1
        # Each unordered pair of complementary nonempty component unions
        # determines its own S as the complement of the two shores.
        distinct_cuts += (1 << (len(components)-1)) - 1
        for C in components:
            bits = C
            while bits:
                b = bits & -bits
                bits ^= b
                marked[b.bit_length()-1] |= alive ^ C
    assert all(not (marked[v] & (adj[v] | (1 << v))) for v in range(N))

    @lru_cache(None)
    def pm(mask):
        if not mask:
            return 1
        b = mask & -mask
        rest = mask ^ b
        options = marked[b.bit_length()-1] & rest
        total = 0
        while options:
            t = options & -options
            options ^= t
            total += pm(rest ^ t)
        return total

    return (distinct_cuts, nx.to_graph6_bytes(G, header=False).strip().decode(),
            nx.edge_connectivity(G), sum(m.bit_count() for m in marked)//2,
            pm(ALL), tuple(split_counts))

rows = [screen(G) for G in cubic_bases()]
survivors = sorted((r for r in rows if r[4]), key=lambda r: (-r[0],r[1]))
print("classes by (edge connectivity of G, marked perfect matching exists):",
      sorted(Counter((r[2], bool(r[4])) for r in rows).items()))
print("matching survivors:", len(survivors))
print("rows: unordered cuts, graph6, edge connectivity, marked pairs, "
      "unoriented perfect matchings, split counts by deletion size")
for row in survivors:
    print(repr(row))
```
