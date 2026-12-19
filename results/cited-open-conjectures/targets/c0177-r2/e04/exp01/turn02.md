```python
from itertools import product, combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose3
import base64, json, zlib

S = (1, 1, 2, 3)
P = [p for p in product(*(range(s+1) for s in S)) if p.count(0) == 1]
swap = [P.index((p[1], p[0], p[2], p[3])) for p in P]
pent = [
    "13524 02345 01345 01425 01235 01234",
    "12534 02345 04135 02415 01235 01234",
    "12354 03425 01354 01245 01253 01234",
    "13254 02435 01543 01524 01253 01234",
    "13524 02345 01435 02415 01253 01234",
    "13254 03425 01345 02514 01253 01234",
    "13425 02354 01543 01452 01325 01234",
]
rim = nx.cycle_graph(16)
rim.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
bases = [nx.petersen_graph(), rim]
for text in pent:
    rr = text.split()
    g = nx.Graph()
    for v, row in enumerate(rr):
        for j, ch in enumerate(row):
            g.add_edge(5*v+j, 5*v+(j+1)%5)
            g.add_edge(5*v+j, 5*int(ch)+rr[int(ch)].index(str(v)))
    bases.append(g)

def relation(g, u, v):
    h = g.copy()
    h.remove_edge(u, v)
    D = dict(nx.all_pairs_shortest_path_length(h))
    n = len(h)
    assert len(D[u]) == n and D[u][v] >= 2
    def var(x, c):
        return 1 + 4*x + c
    cnf = []
    for x in range(n):
        vs = [var(x,c) for c in range(4)]
        cnf.append(vs)
        cnf.extend([-a,-b] for a,b in combinations(vs,2))
        for y in range(x):
            cnf.extend([-var(x,c),-var(y,c)] for c,s in enumerate(S) if D[x][y] <= s)
    def tag(k, i):
        return 4*n + 1 + k*len(P) + i
    for k, x in enumerate((u, v)):
        for i, p in enumerate(P):
            t = tag(k, i)
            for c, d in enumerate(p):
                cnf.extend([-t, -var(y,c)] for y in h if D[x][y] < d)
                if d < S[c]:
                    cnf.append([-t] + [var(y,c) for y in h if D[x][y] == d])
    r = [0]*len(P)
    with Glucose3(bootstrap_with=cnf) as sl:
        for i,j in product(range(len(P)), repeat=2):
            ii,jj = swap[i],swap[j]
            if (i,j) <= (ii,jj) and sl.solve(assumptions=[tag(0,i),tag(1,j)]):
                r[i] |= 1<<j
                r[ii] |= 1<<jj
    return tuple(r)

def transpose(r):
    return tuple(sum(((a>>j)&1)<<i for i,a in enumerate(r)) for j in range(len(P)))

reps, freq = {}, Counter()
for b, g in enumerate(bases):
    assert set(dict(g.degree()).values()) == {3}
    local = set()
    for u,v in sorted(tuple(sorted(e)) for e in g.edges()):
        f = relation(g,u,v)
        for r,l,t in [(f,u,v),(transpose(f),v,u)]:
            reps.setdefault(r,(b,l,t))
            freq[r] += 1
            local.add(r)
    sizes = [sum(a.bit_count() for a in r) for r in local]
    print("base, oriented cuts, distinct raw relations, min/max profile pairs:",
          b, 2*g.number_of_edges(), len(local), min(sizes), max(sizes), flush=True)

records = [[reps[r],freq[r],r] for r in reps]
payload = base64.b85encode(zlib.compress(json.dumps(records,separators=(',',':')).encode(),9)).decode()
print("profiles, total oriented cuts, distinct relations:",len(P),sum(freq.values()),len(records))
print("lossless generators:", payload)
```
