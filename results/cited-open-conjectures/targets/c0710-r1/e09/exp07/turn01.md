```python
from math import gcd, isqrt
from fractions import Fraction
from functools import cache
from collections import Counter, defaultdict
from sympy import factorint

N = 57

def square(x):
    return x >= 0 and isqrt(x)**2 == x

@cache
def factors(x):
    return {int(p): int(e) for p, e in factorint(x).items()}

@cache
def solutions(h, n):
    # Primitive shape. Dilating h,n by g dilates Y,W by g and leaves z unchanged.
    assert gcd(h, n) == 1
    if n == 2*h:                 # Four distinct squares in arithmetic progression
        return ()
    base = h*h*(n*n-h*h)
    out = []
    for c in range(1, 129):
        D = base*c**4
        limit = isqrt(D)
        powers = factors(base).copy()
        for p, e in factors(c).items():
            powers[p] = powers.get(p, 0) + 4*e
        ds = [1]
        for p, e in powers.items():
            old = ds[:]
            pk = 1
            for _ in range(e):
                pk *= p
                if pk > limit:
                    break
                ds.extend(v*pk for v in old if v <= limit//pk)
        for lo in ds:
            hi = D//lo
            delta = hi-lo-2*h*h*c*c
            if delta <= 0 or delta % (4*n*n) or (lo+hi) % (2*n):
                continue
            z = delta//(4*n*n)
            Y = (lo+hi)//(2*n)
            u = isqrt(c*c+4*z)
            if u*u != c*c+4*z or (u-c) % 2:
                continue
            t = (u-c)//2
            s = t+c
            if t <= 0 or gcd(s, t) != 1:
                continue
            assert s*t == z and Y*Y == 4*n*n*z*z+h*h*c*c*(4*z+c*c)
            W = Fraction((2*n*z+Y)*t*t, z*(s*s-t*t))
            out.append((c, s, t, W))
    return tuple(sorted(out))

hits24 = [i for i in range(N) if square(1+24*i)]
print("benchmark", len(hits24), hits24)

# No unlisted forbidden shape is assumed: discard empty shapes by the exact
# bounded factor test itself, before enumerating containing windows.
rows = []
empty = 0
for h in range(1, 6):
    for n in range(h+1, 57-h):
        g = gcd(h, n)
        sols = solutions(h//g, n//g)
        if not sols:
            empty += 1
        for c, s, t, w in sols:
            W = g*w
            A, B = W.as_integer_ratio()
            a, q = (A-h*B)**2, 4*A*B
            left = n+h-56
            hits = [i for i in range(left, 57) if square(a+q*i)]
            assert {0,h,n,n+h} <= set(hits)
            if W >= h:
                roots = [isqrt(a+q*i) for i in (0,h,n,n+h)]
                assert t*(roots[2]+roots[3]) == s*(roots[0]+roots[1])
            counts = [sum(j <= i < j+N for i in hits) for j in range(left, 1)]
            m = max(counts)
            j = left+counts.index(m)
            slope = Fraction(a, q)
            sf = 1
            for p, e in factors(q).items():
                if e % 2:
                    sf *= p
            orbit = (sf, slope % 1)
            bench = orbit == (6, Fraction(1, 24))
            row = (h,n,c,s,t,W,a,q,slope,orbit,bench,m,j,tuple(counts))
            rows.append(row)
            if (h,n,c) == (3,10,1):
                print("control (s,t,W,anchor,step,max,start)", s,t,W,a,q,m,a+j*q)
            if m > len(hits24):
                print("WIN", (N,q,a+j*q), "indices and roots",
                      [(i-j,isqrt(a+q*i)) for i in hits if j <= i < j+N])

assert any(r[:3] == (3,10,1) and r[5] == Fraction(27,2) and r[10] for r in rows)
print("empty placements / total", empty, 250, "factor solutions", len(rows),
      "W<h", sum(r[5] < r[0] for r in rows), "W=h", sum(r[5] == r[0] for r in rows))

for name, selected in (("benchmark", [r for r in rows if r[10]]),
                       ("nonbenchmark", [r for r in rows if not r[10]]),
                       ("nonbenchmark positive-root-sum branch",
                        [r for r in rows if not r[10] and r[5] > r[0]])):
    print(name, "placements/solutions/windows",
          len({r[:2] for r in selected}), len(selected), sum(len(r[13]) for r in selected))
    if not selected:
        continue
    for label, key in (("W", lambda r:r[5]), ("anchor/step", lambda r:r[8]),
                       ("translation and rational square scaling", lambda r:r[9])):
        best = defaultdict(int)
        for r in selected:
            k = key(r)
            best[k] = max(best[k], r[11])
        print(label, "distinct", len(best), "maximum:multiplicity", sorted(Counter(best.values()).items()))
        if name == "nonbenchmark" and label == "anchor/step" and len(best) <= 150:
            for m in sorted(set(best.values())):
                print("max", m, "slopes", " ".join(str(k) for k in sorted(best) if best[k] == m))
    m = max(r[11] for r in selected)
    r = min((r for r in selected if r[11] == m), key=lambda r:(r[7],abs(r[6]+r[7]*r[12]),r[:3]))
    h,n,c,s,t,W,a,q,_,_,_,_,j,_ = r
    print("best example h,n,c,s,t,W,window_start_offset", h,n,c,s,t,W,j,
          "N,q,initial", N,q,a+q*j, "indices and roots",
          [(i,isqrt(a+q*(i+j))) for i in range(N) if square(a+q*(i+j))])
```
