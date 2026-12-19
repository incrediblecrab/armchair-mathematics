```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, prod
import networkx as nx

def parents(G):
    ids, pa = {0: 0}, []
    for u, v in nx.bfs_edges(G, 0):
        ids[v] = len(ids)
        pa.append(ids[u])
    return tuple(pa)

def three_color_key(pa):
    n = len(pa) + 1
    # The digit at a*(n+1)+b counts x^a y^b z^(n-a-b), without carries.
    B = 1 << (n+1)
    assert 3 * 2**(n-1) < B
    dp = [[B**(n+1), B, 1] for _ in range(n)]
    for v in range(n-1, 0, -1):
        a, b, c = dp[v]
        d = dp[pa[v-1]]
        d[0] *= b+c
        d[1] *= a+c
        d[2] *= a+b
    return sum(dp[0])

def forest_counts(pa):
    n = len(pa)+1
    out = [Counter() for _ in range(n)]
    for mask in range(1 << (n-1)):
        sizes, parts = [1]*n, []
        for v in range(n-1, 0, -1):
            if (mask >> (v-1)) & 1:
                sizes[pa[v-1]] += sizes[v]
            else:
                parts.append(sizes[v])
        parts.append(sizes[0])
        out[mask.bit_count()][tuple(sorted(parts, reverse=True))] += 1
    assert [sum(a.values()) for a in out] == [comb(n-1,s) for s in range(n)]
    return out

for n in range(9, 15):
    buckets = defaultdict(list)
    for G in nx.nonisomorphic_trees(n):
        pa = parents(G)
        buckets[three_color_key(pa)].append(pa)
    pairs = [g for g in buckets.values() if len(g) > 1]
    print("order", n, "bucket pairs", sum(comb(len(g), 2) for g in pairs))
    for group in pairs:
        assert len(group) == 2
        A, B = group
        print("parents A,B:", A, B)
        FA, FB = map(forest_counts, (A, B))
        for s, (a, b) in enumerate(zip(FA, FB)):
            if a == b:
                continue
            delta = {k:a[k]-b[k] for k in sorted(a.keys() | b.keys()) if a[k]!=b[k]}
            # t=1-q. For any order-r gadget, t^(r-1) P_R(z) -> z.
            # Thus t^(j*(r-1)+1) L(P_R^j) -> 1/j. At the first
            # differing subset size s this coefficient is independent of R.
            coeff = (-1)**s * sum(Fraction(c, prod(k)) for k,c in delta.items())
            print("first differing number of chosen core edges:", s)
            print("component partitions (singletons omitted), count A minus B:",
                  {tuple(x for x in k if x>1): c for k,c in delta.items()})
            print("coefficient of t^s in t^(n*r)*(F_liftA-F_liftB):", coeff)
            break
```
