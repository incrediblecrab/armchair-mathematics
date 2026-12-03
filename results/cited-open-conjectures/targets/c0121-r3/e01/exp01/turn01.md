```python
import numpy as np
from math import comb

# Axes are (v,w,u), so each last-axis row is the entire D_i slice.
def multiply(f, shifts):
    shape = tuple(n + max(d[a] for d in shifts) for a, n in enumerate(f.shape))
    g = np.zeros(shape, dtype=np.int64)
    for d in shifts:
        g[tuple(slice(x, x+n) for x, n in zip(d, f.shape))] += f
    return g

R = [(0,0,0), (0,0,1), (1,0,1)]
S = [(0,0,0), (1,0,0), (1,1,0)]
T = [(0,0,0), (0,1,0), (0,1,1)]
bound = 33  # Every coefficient and even their sum are <= 3**33 < 2**63.
one = np.ones((1,1,1), dtype=np.int64)
counts = dict(triples=0, nonempty_slices=0, positive_neighbor_pairs=0,
              lc_failures=0, gapped_slices=0, newton_failures=0)
first = {}

def record(kind, r, s, t, j, k, h, row):
    if kind in first:
        return
    row = list(map(int, row))
    result = dict(r=r, s=s, t=t, j=j, k=k, h=h, D=row)
    if kind == "lc":
        b, c, d = row[h-1:h+2]
        L = max(1, (max(j,k)+1)//2)
        while (L+1)**4*c*c >= L**4*b*d:
            L *= 2
        result.update(L=L, padding=(2*L-j,2*L-k),
                      fixed_ABCYZ=(j-k-r,k-h-s+L,h-j-t+L,-2*L,-2*L),
                      lifted_determinant_sign_test=(L+1)**4*c*c-L**4*b*d)
        if L <= 200:
            result["lifted_neighbors"] = [row[i]*comb(2*L,L+i-h)**2
                                           for i in (h-1,h,h+1)]
    first[kind] = result

fr = one
for r in range(bound+1):
    fs = fr
    for s in range(bound-r+1):
        f = fs
        for t in range(bound-r-s+1):
            assert int(f.sum()) == 3**(r+s+t)
            counts["triples"] += 1
            nz = f > 0
            starts = nz[...,0].astype(int) + (nz[...,1:] & ~nz[...,:-1]).sum(axis=-1)
            counts["nonempty_slices"] += np.count_nonzero(starts)
            counts["gapped_slices"] += np.count_nonzero(starts > 1)
            if "gap" not in first and np.any(starts > 1):
                j,k = map(int,np.argwhere(starts > 1)[0])
                row = f[j,k]
                a,b = np.flatnonzero(row)[[0,-1]]
                h = int(a + np.flatnonzero(row[a:b+1] == 0)[0])
                record("gap",r,s,t,j,k,h,row)
            N = r+t
            if N >= 2:
                # Promote before multiplication: squares and Newton weights may exceed int64.
                a = f.astype(object)
                sq = a[...,1:-1]**2
                cross = a[...,:-2]*a[...,2:]
                counts["positive_neighbor_pairs"] += np.count_nonzero(cross)
                bad = sq < cross
                counts["lc_failures"] += np.count_nonzero(bad)
                if "lc" not in first and np.any(bad):
                    j,k,h = map(int,np.argwhere(bad)[0])
                    record("lc",r,s,t,j,k,h+1,f[j,k])
                # Stronger diagnostic only: is D_i / binom(r+t,i) log-concave?
                i = np.arange(1,N,dtype=np.int64)
                weak = sq*(i*(N-i)) < cross*((i+1)*(N-i+1))
                counts["newton_failures"] += np.count_nonzero(weak)
                if "newton" not in first and np.any(weak):
                    j,k,h = map(int,np.argwhere(weak)[0])
                    record("newton",r,s,t,j,k,h+1,f[j,k])
            if t < bound-r-s:
                f = multiply(f,T)
        if s < bound-r:
            fs = multiply(fs,S)
    if r < bound:
        fr = multiply(fr,R)

print("Exhaustive r,s,t >= 0, r+s+t <=", bound)
print(counts)
print("First failures (Newton alone is not a counterexample):",first)
```
