```python
from itertools import product
from math import comb
import numpy as np

def mask(labels):
    return sum(1 << (9-int(i)) for i in labels)

lines = {mask(s) for s in ("123","456","157","247","168","348","269","359")}
grid = list(product(range(2, 6), repeat=3))
orders = list(product(range(4), repeat=3))
base = {}
# For n<=45, a rank-j flat can be specified by j elements, and a
# maximal flag above it by at most 8-j elements (the top is forced).
# Thm 4.9 thus bounds each rank-group sum of H(1) by 90^8.
assert 100 * 90**8 < 2**63

def profiles(p, q):
    cap = []
    for J in range(512):
        n = J.bit_count()
        rp = min(n, 3) - int(J in lines or (p and J == mask("789")))
        rq = min(n, 6) - int(q and J == mask("456789"))
        cap.append(rp + rq)
    r = np.array(cap, dtype=np.int16).reshape((2,)*9)
    # Minimize over membership in J, one label at a time.
    # Any count >=2 can be capped at 2: adding its label to J costs <=2.
    for i in range(9):
        z = np.moveaxis(r, i, 0)
        r = np.moveaxis(np.stack([np.minimum(z[0]+d, z[1])
                                  for d in range(3)]), 0, i)
    flat = np.ones(r.shape, dtype=bool)
    for i in range(9):
        np.moveaxis(flat, i, 0)[:2] &= np.diff(r, axis=i).swapaxes(0,0) \
            if i == 0 else np.moveaxis(np.diff(r, axis=i), i, 0).astype(bool)
    ids = [np.flatnonzero(flat.ravel() & (r.ravel() == j)) for j in range(10)]
    assert len(ids[0]) == len(ids[9]) == 1
    nested = [(int(r[s]), bool(flat[s])) for s in
              [(0,)*6+(2,)*3, (0,)*3+(2,)*6]]
    return ids, nested

def gamma(ids, points):
    # Solve B H*=Z down the top column, keeping [x^0] through [x^4].
    # The unique top contributes Z_d-B_d=(-1)^(d+1)(1+...+x^(d-1)).
    m = np.array(points, dtype=np.int64)
    b = len(m)
    h = np.zeros((3**9,b,5), dtype=np.int64)
    for k in range(9):
        d = 9-k
        h[ids[k], :, :min(d,5)] = (-1)**(d+1)
    for j in range(8,0,-1):
        a = np.zeros_like(h)
        a[ids[j]] = h[ids[j]]
        for i in range(9):
            v = a.reshape(3**i, 3, 3**(8-i), b, 5)
            # Supersets of 0 have multiplicities (1,m_i,1);
            # supersets of a fixed singleton have multiplicities (0,1,1).
            v[:,0] += v[:,1] * m[:,i//3,None]
            v[:,0] += v[:,2]
            v[:,1] += v[:,2]
        for k in range(j):
            d = j-k
            u = np.cumsum(a[ids[k]], axis=-1)
            if d+1 < 5:
                u[...,d+1:] -= u[...,:-(d+1)].copy()
            h[ids[k]] += (-1)**(d+1) * u
    ans = []
    for row in h[0].tolist():
        g = []
        for i in range(5):
            g.append(row[i] - sum(g[j]*comb(8-2*j,i-j) for j in range(i)))
        ans.append(tuple(g))
    return ans

def diffs(data):
    a = np.array(data, dtype=object).reshape(4,4,4,5)
    for axis in range(3):
        v = np.moveaxis(a, axis, 0)
        for k in range(1,4):
            v[k:] = v[k:] - v[k-1:-1]
    return a

def margins(g):
    def val(d):
        return sum((-1)**i * d**(4-i) * g[i] for i in range(5))
    return (g[4], -val(1), val(4), -val(32), g[0])

for p,q in product(range(2), repeat=2):
    ids, nested = profiles(p,q)
    data = []
    for i in range(0,64,8):
        data.extend(gamma(ids, grid[i:i+8]))
    A = diffs(data)
    base[p,q] = data[0]
    extra = (6,2,4)
    predicted = sum((A[s] * np.prod([comb(extra[i]-2,s[i]) for i in range(3)],
                                      dtype=object) for s in orders))
    assert tuple(predicted) == gamma(ids,[extra])[0]
    rows = [(s,tuple(A[s]),margins(A[s])) for s in orders if any(A[s])]
    bad = [(s,g,v) for s,g,v in rows if min(v)<0]
    print("toggles", (p,q), "nested (rank,flat)", nested,
          "flat profile counts", [len(u) for u in ids], flush=True)
    print("G_222", data[0], "baseline margins", margins(data[0]),
          "nonzero rows", len(rows), "zero orders", [s for s in orders if not any(A[s])])
    print("min signed margins over nonzero rows",
          tuple(min(v[i] for s,g,v in rows) for i in range(5)),
          "strict, weak-only, failing", sum(min(v)>0 for s,g,v in rows),
          sum(min(v)==0 for s,g,v in rows), len(bad))
    if bad:
        print("failing rows", bad)
        import sympy as sp
        t = sp.symbols("t")
        for pt,g in zip(grid,data):
            if min(margins(g)) <= 0:
                f = sp.Poly(sum(c*t**i for i,c in enumerate(g)), t)
                sf = f.sqf_part()
                if sf.count_roots(-sp.oo,0) != sf.degree():
                    print("candidate", pt, g, "squarefree Sturm", sf.sturm())
    print(flush=True)

print("mixed toggle difference at 222",
      tuple(base[1,1][i]-base[1,0][i]-base[0,1][i]+base[0,0][i] for i in range(5)))
```
