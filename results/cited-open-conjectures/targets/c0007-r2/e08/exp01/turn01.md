```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
import networkx as nx

# Split at a maximum-red-degree pivot p: A=N_red(p), B=the outsiders.
# s[i] is the number of blue edges from B[i] to A. If H=red[B],
# E=|A|+e(A)+|A||B|-q, where q=sum(s)-e(H).
atlas = nx.graph_atlas_g()

def profiles(k, D, h, qmax):
    rows = []
    E = list(combinations(range(h), 2))
    for H in atlas:
        if len(H) != h:
            continue
        H = nx.convert_node_labels_to_integers(H, ordering="sorted")
        pairs = set(tuple(sorted(e)) for e in H.edges())
        b = len(pairs)
        if b > qmax:
            continue
        # Apply the induced density floor also with the pivot (blue to all of B).
        if any(sum(e in pairs for e in combinations(S, 2)) < comb(len(S)-3, 2)
               for j in range(5, h+1) for S in combinations(range(h), j)):
            continue
        adj = [set(H[i]) for i in range(h)]
        tests = []
        for j in range(2, k+1):
            for S in combinations(range(h), j):
                if all(e in pairs for e in combinations(S, 2)):
                    if j == k:
                        tests.append(((), 1))
                    else:
                        # The common red neighbourhood cannot contain K_(k-j).
                        cap = {1: 0, 2: 5, 3: 12}[k-j]
                        tests.append((S, D + len(set.intersection(*(adj[i] for i in S))) - cap))
        if ((), 1) in tests:
            continue
        aut = [p for p in permutations(range(h))
               if all(tuple(sorted((p[i], p[j]))) in pairs for i,j in pairs)]
        deg = tuple(map(len, adj))
        mask = sum(1 << t for t,e in enumerate(E) if e in pairs)
        def visit(s, budget):
            i = len(s)
            if any((not S or S[-1] < i) and sum(s[t] for t in S) < lo for S,lo in tests):
                return
            if i == h:
                if all(s <= tuple(s[t] for t in p) for p in aut):
                    rows.append((sum(s)-b, mask, s))
                return
            # d_red(B[i])=D-s[i]+deg[i] <= D.
            for x in range(deg[i], min(D, deg[i]+budget)+1):
                visit(s+(x,), budget-(x-deg[i]))
        visit((), qmax-b)
    return sorted(rows)

for D,h in [(12,5),(11,6)]:
    r = profiles(4,D,h,13)
    q = min(x[0] for x in r)
    tmax = {12:29, 11:27}[D]
    print("18-side pivot", D, "min q", q, "counts", sorted(Counter(x[0] for x in r).items()),
          "edge cap", min(9*D,D*(h+1)+tmax-q))

r25 = profiles(5,18,6,13)
print("25-vertex outsider profiles by q:", sorted(Counter(x[0] for x in r25).items()))
for q in sorted(set(x[0] for x in r25)):
    if q <= 11:
        print("q", q, "red[B] mask : number of deficit orbits",
              sorted((hex(m),c) for m,c in Counter(m for v,m,s in r25 if v==q).items()))
```

