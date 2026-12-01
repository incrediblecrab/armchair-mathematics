```python
from itertools import combinations
from functools import lru_cache
from math import comb, perm
import numpy as np
from scipy.sparse import csr_matrix

pairs = [
    (((0,1),(1,3)), ((0,3),(1,3))),
    (((0,1),(0,2),(2,3)), ((0,2),(0,3),(1,2))),
]
rotor = [e for i in range(4) for e in
         ((i,4+i),(4+i,8+i),(8+i,(i+1)%4),(4+i,4+(i+1)%4))]
merge = {(a,b): bytes(a if j == b else j for j in range(256))
         for a,b in combinations(range(12), 2)}

def flag_counts(T):
    edges = rotor + list(T)
    assert perm(len(edges), 11) < 2**63
    level = [bytes(range(12))]
    partial, incidence = {}, {}
    flags = np.ones(1024, dtype=np.int64)
    for q in range(1, 11):
        nxt, row, col = {}, [], []
        for j, blocks in enumerate(level):
            adj = set()
            for u,v in edges:
                a,b = blocks[u], blocks[v]
                if a != b:
                    adj.add((a,b) if a < b else (b,a))
            for ab in adj:
                h = blocks.translate(merge[ab])
                row.append(nxt.setdefault(h, len(nxt)))
                col.append(j)
        C = csr_matrix((np.ones(len(row), dtype=bool), (row,col)),
                       shape=(len(nxt), len(level)))
        # Boolean products record containment once, not the number of cover paths.
        incidence = {p: C @ I for p,I in incidence.items()}
        if q > 1:
            incidence[q-1] = C
        B = np.ones((len(nxt), 1 << (q-1)), dtype=np.int64)
        for p,I in incidence.items():
            assert I.dtype == bool
            B[:, (1 << (p-1)):(1 << p)] = I @ partial[p]
        partial[q] = B
        flags[(1 << (q-1)):(1 << q)] = B.sum(axis=0)
        level = list(nxt)
    return list(map(int, flags))

@lru_cache(None)
def mobius_chain_weight(k, mask):
    # In (4.1) expand every Mobius number into signed strict chains.
    # For one refined flag, sum over all ways to mark c_0 < ... < c_m = top.
    ranks = [0] + [j for j in range(1,k) if mask & (1 << (j-1))] + [k]
    ways = []
    for j,r in enumerate(ranks):
        w = [1] + [0]*(k-1)  # start the marked chain here
        for i,s in enumerate(ranks[:j]):
            for shift in range(1, r-s):
                for d,c in enumerate(ways[i][:k-shift]):
                    w[d+shift] += c
        ways.append(w)
    sign = (-1)**(k + len(ranks)-1)
    return tuple(sign*c for c in ways[-1])

def polys(k, flags):
    h = [0]*k
    for m in range(1 << (k-1)):
        for i,c in enumerate(mobius_chain_weight(k,m)):
            h[i] += flags[m]*c
    d, g = k-1, []
    for j in range(d//2+1):
        g.append(h[j] - sum(c*comb(d-2*i,j-i) for i,c in enumerate(g)))
    assert all(v == sum(c*comb(d-2*i,j-i) for i,c in enumerate(g)
                        if i <= j <= d-i) for j,v in enumerate(h))
    # Independently apply (4.9) by flag-h inversion.
    beta = flags[:1 << d]
    for j in range(d):
        for m in range(1 << d):
            if m & (1 << j):
                beta[m] -= beta[m ^ (1 << j)]
    g2 = [0]*len(g)
    for a in range(1 << (d-1)):
        if not (a & (a << 1)):
            g2[a.bit_count()] += beta[((1 << d)-1) ^ a]
    assert g == g2
    return tuple(g)

vectors = {k: [] for k in range(7,12)}
for T,U in pairs:
    f,h = flag_counts(T),flag_counts(U)
    diff = [b-a for a,b in zip(f,h)]
    print("PAIR",T,U,flush=True)
    print("changed flag entries grouped by largest interior rank 1..10:",
          [sum(z != 0 for z in diff[1<<(q-1):1<<q]) for q in range(1,11)])
    print("first differing flag:",
          next(([i+1 for i in range(10) if m & (1<<i)], f[m], h[m])
               for m,z in enumerate(diff) if z))
    for k in vectors:
        g,v = polys(k,f),polys(k,h)
        vectors[k].extend((g,v))
        print(k, "independent (4.1)=(4.9)", g, tuple(b-a for a,b in zip(g,v)),
              flush=True)

cuts = {3:(16,2), 4:(32,8,1), 5:(64,16,4,1)}
for k,vs in vectors.items():
    n = len(vs[0])-1
    minima = []
    for j,b in enumerate(cuts[n], start=1):
        minima.append(min((-1)**j * sum(c*(-1)**i*b**(n-i) for i,c in enumerate(g))
                          for g in vs))
    print("rank", k, "points -1/b for b =", cuts[n],
          "minimum signed cleared evaluations:", minima)
```
