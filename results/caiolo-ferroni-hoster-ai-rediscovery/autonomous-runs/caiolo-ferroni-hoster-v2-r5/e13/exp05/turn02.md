```python
from itertools import product
from math import comb, prod
import numpy as np

def mask(s):
    return sum(1 << (9-int(c)) for c in s)

lines = {mask(s) for s in ("123","456","157","247","168","348","269","359")}
grid = list(product(range(2, 6), repeat=3))
orders = list(product(range(4), repeat=3))
N = 3**9
# At most 45 elements. There are at most 45^j rank-j flats and at
# most 45^(8-j) maximal flags above each proper rank-j flat. By 4.9
# and the descent labeling, H*(1) above it is <= 2^(8-j)*45^(8-j).
assert 100 * 90**8 < 2**63

def profiles(p, q):
    cap = []
    for J in range(512):
        n = J.bit_count()
        rp = min(n, 3) - int(J in lines or (p and J == mask("789")))
        rq = min(n, 6) - int(q and J == mask("456789"))
        cap.append(rp + rq)
    r = np.array(cap, dtype=np.int16).reshape((2,)*9)
    for i in range(9):
        z = np.moveaxis(r, i, 0)
        r = np.moveaxis(np.stack([np.minimum(z[0]+d, z[1])
                                  for d in range(3)]), 0, i)
    flat = np.ones(r.shape, dtype=bool)
    for i in range(9):
        increments = np.moveaxis(np.diff(r, axis=i), i, 0)
        assert np.all((increments == 0) | (increments == 1))
        np.moveaxis(flat, i, 0)[:2] &= (increments == 1)
    ids = [np.flatnonzero(flat.ravel() & (r.ravel() == j)) for j in range(10)]
    assert ids[0].tolist() == [0] and ids[9].tolist() == [N-1]
    nested = [(int(r[s]), bool(flat[s])) for s in
              [(0,)*6+(2,)*3, (0,)*3+(2,)*6]]
    return ids, nested

def gamma(ids, points):
    # Top column of BH*=Z, truncated modulo x^5. The top's net
    # contribution to a corank-d flat is Z_d-B_d.
    m = np.array(points, dtype=np.int64)
    b = len(m)
    h = np.zeros((N,b,5), dtype=np.int64)
    for k in range(9):
        d = 9-k
        h[ids[k], :, :min(d,5)] = (-1)**(d+1)
    for j in range(8,0,-1):
        a = np.zeros_like(h)
        a[ids[j]] = h[ids[j]]
        for i in range(9):
            v = a.reshape(3**i, 3, 3**(8-i), b, 5)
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

def flag_gamma(ids, pt):
    # Independent lower-to-upper flag count, followed by Theorem 4.9.
    mult = np.ones((3,)*9, dtype=np.int64)
    for i in range(9):
        np.moveaxis(mult, i, 0)[1] *= pt[i//3]
    mult = mult.ravel()
    f = [0]*256
    def visit(T, k, w):
        f[T] = int(w @ mult[ids[k]])
        if k == 8:
            return
        a = np.zeros(N, dtype=np.int64)
        a[ids[k]] = w
        for i in range(9):
            v = a.reshape(3**i,3,3**(8-i))
            v[:,2] += pt[i//3]*v[:,1] + v[:,0]
            v[:,1] += v[:,0]
        for j in range(k+1,9):
            visit(T | (1 << (j-1)), j, a[ids[j]])
    visit(0, 0, np.ones(1,dtype=np.int64))
    for i in range(8):
        for T in range(256):
            if T & (1 << i):
                f[T] -= f[T ^ (1 << i)]
    assert min(f) >= 0
    g = [0]*5
    for S in range(128):
        if not (S & (S << 1)):
            g[S.bit_count()] += f[255 ^ S]
    return tuple(g)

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

base = {}
for p,q in product(range(2), repeat=2):
    ids, nested = profiles(p,q)
    data = []
    for i in range(0,64,8):
        data.extend(gamma(ids, grid[i:i+8]))
    A = diffs(data)
    base[p,q] = data[0]
    extra = (6,2,4)
    predicted = sum(A[s] * prod(comb(extra[i]-2,s[i]) for i in range(3))
                    for s in orders)
    assert tuple(predicted) == gamma(ids,[extra])[0] == flag_gamma(ids,extra)
    assert data[0] == flag_gamma(ids,(2,2,2))
    rows = [(s,tuple(A[s]),margins(A[s])) for s in orders if any(A[s])]
    bad = [(s,g,v) for s,g,v in rows if min(v)<0]
    print("toggles", (p,q), "nested (rank,flat)", nested,
          "flat profile counts", [len(u) for u in ids])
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
