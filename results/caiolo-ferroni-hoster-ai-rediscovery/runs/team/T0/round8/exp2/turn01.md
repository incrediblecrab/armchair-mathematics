```python
from itertools import product, combinations
from math import comb
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

t = sp.symbols("t")
I, P12, P23 = (0,1,2,3), (1,0,2,3), (0,2,1,3)
results = []

def p(z):
    return ((1,0), (0,1), (1,1), (1,z))

def experiment(name, third):
    perms = (I, P23, third)
    matched = [[(i, perm[i], k) for i in range(4)] for k, perm in enumerate(perms)]
    cols = list(dict.fromkeys(list(product(range(2), repeat=3)) + sum(matched, [])))
    n = len(cols)
    masks = np.arange(1 << n, dtype=np.int32)
    pc = np.fromiter((i.bit_count() for i in range(1 << n)), np.int8)
    parity = 1 - 2*(pc % 2)
    bysize = [masks[pc == k] for k in range(9)]
    w = ((1,0), (0,1), (1,1))
    u = p(2)

    def minors(b):
        v = p(b)
        matrix = [[u[i][a]*v[j][c]*w[k][e] for i,j,k in cols]
                  for a,c,e in product(range(2), repeat=3)]
        d = np.zeros(1 << n, dtype=np.int64)
        d[0] = 1
        for row, targets in zip(matrix, bysize[1:]):
            for j, entry in enumerate(row):
                if entry:
                    bit = 1 << j
                    s = targets[(targets & bit) != 0]
                    d[s] += entry * parity[s >> (j+1)].astype(np.int64) * d[s ^ bit]
        return d[bysize[8]]

    a,b,c,d = [minors(z) for z in range(4)]
    d1, d2, d3 = b-a, c-2*b+a, d-3*c+3*b-a
    pol = np.column_stack((6*a, 6*d1-3*d2+2*d3, 3*d2-3*d3, d3))
    assert np.array_equal(pol @ np.array([1,-1,1,-1]), 6*minors(-1))
    distinct = np.unique(pol, axis=0)
    roots = set()
    for row in distinct:
        if np.any(row):
            f = sp.Poly.from_list([int(z) for z in row[::-1]], t, domain=sp.QQ)
            roots.update(f.ground_roots())
    roots -= {0, 1}
    generic = next(sp.Integer(i) for i in range(3, 1000) if i not in roots)
    print(name, "columns", n, "maximal minors", len(pol),
          "generically nonzero", int(np.any(pol,axis=1).sum()),
          "max degree", max(np.flatnonzero(np.any(pol != 0,axis=0))),
          "exceptional rational b", sorted(roots), "generic", generic, flush=True)

    def analyze(z):
        num, den = map(int, sp.fraction(z))
        val = sum(pol[:,j].astype(object) * num**j * den**(3-j) for j in range(4))
        bases = bysize[8][val != 0]
        independent = np.zeros(1 << n, dtype=bool)
        independent[bases] = True
        for j in range(n):
            pair = independent.reshape(-1, 2, 1 << j)
            pair[:,0] |= pair[:,1]
        rank = np.where(independent, pc, np.int8(0))
        for j in range(n):
            pair = rank.reshape(-1, 2, 1 << j)
            np.maximum(pair[:,0], pair[:,1], out=pair[:,1])
        assert rank[-1] == 8
        slice_ranks = []
        for perm, group in zip(perms, matched):
            bits = [1 << cols.index(col) for col in group]
            r = int(rank[sum(bits)])
            assert all(rank[sum(tr)] == 3 for tr in combinations(bits,3))
            assert r == (3 if z == (sp.Rational(1,2) if perm == P12 else 2) else 4)
            slice_ranks.append(r)
        flat = np.ones(1 << n, dtype=bool)
        for j in range(n):
            rp = rank.reshape(-1, 2, 1 << j)
            flat.reshape(-1, 2, 1 << j)[:,0] &= rp[:,0] < rp[:,1]
        levels = [masks[flat & (rank == h)] for h in range(9)]

        # Each column counts chains below an endpoint, by the mask of ranks visited.
        W = {}
        for h in range(1,9):
            hi = levels[h]
            dst = np.ones((len(hi), 1 << (h-1)), dtype=np.int64)
            for j in range(1,h):
                lo = levels[j]
                step = max(1, 500000 // len(lo))
                for start in range(0,len(hi),step):
                    block = hi[start:start+step, None]
                    inc = csr_matrix((block & lo) == lo)
                    dst[start:start+step, 1<<(j-1):1<<j] = inc @ W[j]
            W[h] = dst
        flagh = W[8][0].copy()
        for j in range(7):
            pair = flagh.reshape(-1, 2, 1 << j)
            pair[:,1] -= pair[:,0]
        assert min(flagh) >= 0
        g = tuple(sum(int(flagh[127 ^ s]) for s in range(64)
                      if not (s & (s << 1)) and s.bit_count() == k) for k in range(4))
        assert g[0] == int(parity[rank == 8].sum())
        G = sp.Poly.from_list(list(g[::-1]), t)
        neg = int(G.count_roots(-sp.oo, 0))
        disc = int(G.discriminant())
        print(name, str(z) if z != generic else f"generic({z})",
              "slice ranks", ''.join(map(str,slice_ranks)), "bases", len(bases),
              "flats", tuple(map(len,levels)), "gamma", g, "negative roots", neg, flush=True)
        if neg != 3:
            H = [sum(g[j]*comb(7-2*j,k-j) for j in range(4) if j <= k <= 7-j)
                 for k in range(8)]
            print("CHECK", name, z, "H ascending", H, "gamma discriminant", disc, flush=True)
        results.append((name,z,g,disc))

    for z in [generic] + sorted(roots):
        analyze(z)

for name, third in [("id",I), ("(12)",P12), ("(23)",P23)]:
    experiment(name,third)

print("strata",len(results),"distinct gamma vectors",len({row[2] for row in results}))
print("minimum gamma discriminant", min((d,n,str(z)) for n,z,g,d in results))
for num,den in [(-8,1),(-2,1),(-1,1),(-1,2),(-1,4),(-1,8),(-1,16),(0,1)]:
    v = [sum(g[j]*num**j*den**(3-j) for j in range(4)) for _,_,g,_ in results]
    print("cut",str(sp.Rational(num,den)),"range of denominator-cleared values",min(v),max(v))
```
