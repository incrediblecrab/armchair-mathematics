```python
from collections import Counter
from fractions import Fraction
from math import comb, isqrt, prod

def component(m, p, nu, skew):
    a = 3*m - 2
    h, n = 2*a, a+2
    D = h*(a+4) + comb(a, 2) + 1 - n
    # q^shift times a quotient of q-integers [r]^e[r].
    shift = p*a - comb(p, 2) + sum(comb(t, 2) for t in nu)
    e = Counter([n-2*p, *range(1, a-p)])
    for i in range(p):
        e.update([h-a+i, 2-i])
    e.update(range(h, h+2-p))
    # Principal hook-content for s_{nu'}(1,q,...,q^{h-1}).
    for i, t in enumerate(nu, 1):
        for j in range(1, t+1):
            e[h+i-j] += 1
            e[t-j + sum(u >= j for u in nu) - i + 1] -= 1
    if skew == "one":
        e[h] += 1
    elif skew in ("vertical", "horizontal"):
        vertical = skew == "vertical"
        shift += int(vertical)
        e.update([h, h-1 if vertical else h+1])
        e[2] -= 1

    assert 2*shift + sum((r-1)*v for r,v in e.items()) == D
    mass, rem = divmod(prod(r**v for r,v in e.items() if v>0),
                        prod(r**(-v) for r,v in e.items() if v<0))
    assert not rem
    var = Fraction(sum((r*r-1)*v for r,v in e.items()), 12)

    # Convert to (1-q^r) factors, then extract by exact formal series arithmetic.
    e[1] -= sum(e.values())
    top = D//2 - shift
    c = [1] + [0]*top
    for r,v in sorted(e.items()):
        for _ in range(max(v, 0)):
            for d in range(top, r-1, -1):
                c[d] -= c[d-r]
    for r,v in sorted(e.items(), reverse=True):
        for _ in range(max(-v, 0)):
            for d in range(r, top+1):
                c[d] += c[d-r]
    c = [0]*shift + c
    assert min(c) >= 0 and 2*sum(c) - (c[-1] if D%2 == 0 else 0) == mass
    return c, var

def ceilroot(k):
    return isqrt(k) + (isqrt(k)**2 != k)

counts = Counter()
print("Ratios below are exact floors in millionths; z-grid = (0,-1/2,-1).")
for m in [*range(2, 25), 32, 48, 64]:
    a = 3*m-2
    D = 2*a*(a+4) + comb(a, 2) + 1 - (a+2)
    N0, var0 = component(m, 0, (m,m,m), "empty")
    N1, _ = component(m, 1, (m,m,m-1), "one")
    V, _ = component(m, 2, (m,m,m-2), "vertical")
    H, _ = component(m, 2, (m,m-1,m-1), "horizontal")
    N2 = [v+h for v,h in zip(V,H)]
    f = [x-y+z for x,y,z in zip(N0,N1,N2)]
    for d,c in enumerate(f):
        counts[(c>0)-(c<0)] += 1 if 2*d == D else 2
    if min(f) < 0:
        d = next(d for d,c in enumerate(f) if c<0)
        print("NEGATIVE", m,a,2*a,D,d,N0[d],N1[d],N2[d],f[d], flush=True)
        break
    if m in (2,4,8,16,24,32,48,64):
        ds = [(D-ceilroot(j*j*a**3))//2 for j in range(3)]
        ratios = [10**6*f[d]//N0[d] for d in ds]
        band = [10**6*f[d]//N0[d] for d in range(ds[-1], D//2+1) if N0[d]]
        print("m,D =",m,D, "ratios =",ratios, "whole |z|<=1 range (rounded down) =",
              (min(band),max(band)), "Var(N0)/a^3 =",var0/a**3, flush=True)
    if m == 2:
        for d in ds:
            print("m=2: d,N0,N1,N2,signed =",d,N0[d],N1[d],N2[d],f[d])
print("Full degree counts:",dict(sorted(counts.items())))
```
