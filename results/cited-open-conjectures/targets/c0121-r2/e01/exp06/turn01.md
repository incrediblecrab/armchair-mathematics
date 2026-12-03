```python
import numpy as np
import sympy as sp

a,b,c,d,e = sp.symbols("a b c d e")
p04 = (a+b*d)/c
p03 = (a+p04)/b
p15 = (c+d)/a
p06 = (1+d)/e
p35 = (1+c)/b
variables = [(1+p03)/a, (1+p06*p15)/d, (p03+p06*p35)/d]
denoms = [a*b*c, a*d*e, b*c*d*e]
nums = [a*(1+c)+b*(c+d), a*e+(c+d)*(1+d),
        b*d*e+(1+c)*(a*e+c*(1+d))]
terms = []
for u, den, f, delta in zip(variables, denoms, nums, [1,0,0]):
    assert sp.cancel(u*den-f) == 0
    ts = []
    for (A,B,C,D,E), w in sp.Poly(f,a,b,c,d,e).terms():
        assert E == A+B-delta and w == 1
        ts.append((A,B,C,D))
    terms.append(ts)
print("Ptolemy numerators verified; term counts:", list(map(len,terms)), flush=True)

N = 16
assert 7**N <= np.iinfo(np.uint64).max
unit = np.ones((1,1,1,1), dtype=np.uint64)
def multiply(p, ts):
    shape = tuple(n+max(u[j] for u in ts) for j,n in enumerate(p.shape))
    out = np.zeros(shape, dtype=p.dtype)
    for u in ts:
        out[tuple(slice(h,h+n) for h,n in zip(u,p.shape))] += p
    return out

# Counts by degree: power triples, non-singleton c/d slices, positive
# interior centers, and equality cases among those centers.
stats = [[0]*4 for _ in range(N+1)]
U = 2**32-1

def inspect(p,r,s,t):
    rec = stats[r+s+t]
    rec[0] += 1
    assert int(p.sum(dtype=np.uint64)) == 4**r*5**s*7**t
    for ax in (2,3):
        v = np.moveaxis(p,ax,-1)
        pos = v != 0
        lengths = pos.sum(axis=-1)
        rec[1] += int(np.count_nonzero(lengths >= 2))
        starts = pos[...,0].astype(int) + ((~pos[...,:-1]) & pos[...,1:]).sum(axis=-1)
        if np.any(starts > 1):
            idx = tuple(np.argwhere(starts > 1)[0])
            print("GAP", (r,s,t), "axis", "cd"[ax-2], "fixed numerator indices A,B,other", idx,
                  "full numerator line", v[idx].tolist(), flush=True)
            raise SystemExit
        if v.shape[-1] < 3:
            continue
        x,y,z = v[...,:-2],v[...,1:-1],v[...,2:]
        active = (x != 0) & (z != 0)
        rec[2] += int(np.count_nonzero(active))
        safe = active if int(p.max()) <= U else active & (x<=U) & (y<=U) & (z<=U)
        lhs, rhs = y[safe]**2, x[safe]*z[safe]
        rec[3] += int(np.count_nonzero(lhs == rhs))
        if np.any(lhs < rhs):
            j = np.flatnonzero(lhs < rhs)[0]
            idx = tuple(arr[j] for arr in np.nonzero(safe))
            print("LC FAIL", (r,s,t), "axis", "cd"[ax-2], "fixed numerator indices A,B,other",
                  idx[:-1], "middle numerator index", idx[-1]+1,
                  "full numerator line", v[idx[:-1]].tolist(), flush=True)
            raise SystemExit
        if safe is not active:
            big = active & ~safe
            by = y[big].astype(object)
            lhs, rhs = by*by, x[big].astype(object)*z[big].astype(object)
            rec[3] += int(np.count_nonzero(lhs == rhs))
            if np.any(lhs < rhs):
                j = np.flatnonzero(lhs < rhs)[0]
                idx = tuple(arr[j] for arr in np.nonzero(big))
                print("LC FAIL", (r,s,t), "axis", "cd"[ax-2], "fixed numerator indices A,B,other",
                      idx[:-1], "middle numerator index", idx[-1]+1,
                      "full numerator line", v[idx[:-1]].tolist(), flush=True)
                raise SystemExit

pr = unit
for r in range(N+1):
    prs = pr
    for s in range(N-r+1):
        p = prs
        for t in range(N-r-s+1):
            inspect(p,r,s,t)
            if r+s+t < N:
                p = multiply(p,terms[2])
        if r+s < N:
            prs = multiply(prs,terms[1])
    if r < N:
        pr = multiply(pr,terms[0])
print("degree : triples, nonsingleton slices, positive interior centers, LC equalities")
for h, line in enumerate(stats):
    print(h, *line)
print("TOTAL", *map(sum,zip(*stats)), "no gaps or LC failures")
```
