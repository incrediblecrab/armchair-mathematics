```python
from itertools import accumulate
from math import comb, gcd
from functools import reduce
from time import monotonic

R = 80
ranks = list(range(19, R + 1))
samples = {r: [] for r in ranks}
start = monotonic()

def sample(m):
    c, T = [1], [[1]]
    for r in range(1, R + 1):
        a = 1 + (r-1)*m
        c = [a*v+w for v,w in zip(c+[0], [0]+c)]
        diff = [0]*(r+1)
        for k in range(r-1):
            for j,v in enumerate(T[k]):
                w = c[k]*v
                diff[j+1] += w
                diff[j+r-k] -= w
        T.append(list(accumulate(diff))[:r])
        if r not in samples or m > r+1:
            continue
        h = T[r].copy()
        for k in range(r):
            for j,v in enumerate(T[k]):
                h[j] += c[k]*v
        assert h == h[::-1] and h[0] == c[0]
        g = []
        for j in range((r-1)//2+1):
            g.append(h[j]-sum(v*comb(r-1-2*i,j-i) for i,v in enumerate(g)))
        samples[r].append(g)

for m in range(1, R+2):
    sample(m)

def tail_rows(S):
    # At m=r+s, gamma = sum_j binom(s+j-1,j) nabla^j gamma(r).
    # All basis weights are nonnegative for real s>=0; the first is 1.
    v, rows = S[:-1][::-1], []
    while v:
        rows.append(v[0])
        v = [[x-y for x,y in zip(a,b)] for a,b in zip(v,v[1:])]
    assert [sum(col) for col in zip(*rows)] == S[-1]  # s=1
    return rows

def separators(rows,r):
    d = len(rows[0])-1
    if not all(p[0]>0 and p[-1]>0 for p in rows):
        return None
    rows = [rows[0], *rows[-1:], *rows[1:-1]] if len(rows)>1 else rows
    pp = []
    for p in rows:
        c = reduce(gcd,p)
        pp.append([v//c for v in reversed(p)])
    for bits in (2,4,6):
        pts, target = [], -1
        for e in range(-r-3,18):
            for a in range(1<<bits, 2<<bits):
                u, s = -(a << max(e-bits,0)), max(bits-e,0)
                for p in pp:
                    v = p[0]
                    for j in range(1,d+1):
                        v = v*u+(p[j] << (s*j))
                    if target*v <= 0:
                        break
                else:
                    pts.append((u,s))
                    target = -target
                    if len(pts)==d-1:
                        return pts
    return None

done, missing = [], []
for r in ranks:
    S = samples[r]
    pts = separators(tail_rows(S),r)
    if pts is None:
        missing.append(r)
        print("rank",r,"uniform tail sign test inconclusive",flush=True)
    else:
        for m,g in enumerate(S[:r-1],1):
            if separators([g],r) is None:
                import sympy as sp
                z = sp.Symbol("z")
                p = sp.Poly.from_list(g[::-1],z,domain=sp.ZZ).sqf_part()
                nr = p.count_roots(-sp.oo,0)
                print("individual Sturm fallback",r,m,p.degree(),nr,flush=True)
                if nr != p.degree():
                    print("COUNTEREXAMPLE r,m,gamma ascending:",r,m,g,flush=True)
                    raise SystemExit
        done.append(r)
        if r in (19,32,64,80):
            print("rank",r,"all integer orders certified; tail m>=",r,
                  "separators (u,s) denoting u/2^s:",pts,flush=True)
    if monotonic()-start>215:
        break
print("ranks certified for EVERY integer m>=1:",done,
      "uniform test inconclusive:",missing,flush=True)
```
