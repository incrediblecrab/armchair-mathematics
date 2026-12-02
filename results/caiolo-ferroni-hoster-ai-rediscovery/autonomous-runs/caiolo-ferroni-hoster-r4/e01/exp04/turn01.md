```python
from functools import cache
from sympy import ZZ, primerange
from sympy.polys.rings import ring

R, w, t = ring("w,t", ZZ)
q = w + 2

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    return gaussian(n-1, k-1) + q**k * gaussian(n-1, k)

def gamma(r, axis, h):
    @cache
    def flags(s, u, mask):
        if not mask:
            return R.one
        k = mask.bit_length()
        rest = mask ^ (1 << (k-1))
        total = R.zero
        for b in range(u+1):
            a = k-b
            if not (0 <= a <= s) or (not axis and b == 0):
                continue
            n = gaussian(s, a) * q**(b*(s-a))
            if (u, b) == (2, 1):
                n *= h
            total += n * flags(a, b, rest)
        return total

    full = (1 << (r-1))-1
    beta = [flags(r-2, 2, m) for m in range(full+1)]
    for j in range(r-1):
        for m in range(full+1):
            if m & (1 << j):
                beta[m] -= beta[m ^ (1 << j)]
    g = [R.zero for _ in range((r-1)//2+1)]
    for m in range(1 << (r-2)):
        if not (m & (m << 1)):
            g[m.bit_count()] += beta[full ^ m]
    return g

def disc(g):
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def at_p(f, p):
    assert all(j == 0 for i, j in f)
    return sum(int(c)*(p-2)**i for (i, j), c in f.items())

for r, axis in [(6, False), (6, True), (7, False)]:
    lo, hi = gamma(r, axis, R(2)), gamma(r, axis, q+1)
    # h=(2+(p+1)t)/(1+t). Every flag is affine in h, so the
    # following is (1+t)G at that h, including both endpoints by limits.
    D = disc([a+t*b for a, b in zip(lo, hi)])
    e = 2 if r == 6 else 4
    print("\nrank", r, "axis", "retained" if axis else "omitted", flush=True)
    for j in range(e+1):
        row = {i:int(c) for (i,k),c in D.items() if k == j}
        print("  t^%d: degree_w, nonzero count, min coeff, constant =" % j,
              (max(row, default=-1), len(row), min(row.values(), default=0), row.get(0,0)))
    certified = (all(c >= 0 for c in D.values()) and
                 D.get((0,0),0) > 0 and D.get((0,e),0) > 0)
    print("  coefficient certificate for ALL p>=2, 2<=h<=p+1:", certified)
    for h, g in [(2,lo), (3,hi)]:
        v = [at_p(f,2) for f in g]
        print("  p=2 h=%d G ascending =" % h, v, "disc =", disc(v))
    if not certified:
        cases = 0
        found = False
        for p in primerange(2, 1000):
            p = int(p)
            a, b = ([at_p(f,p) for f in v] for v in (lo,hi))
            slope = [(y-x)//(p-1) for x,y in zip(a,b)]
            assert all(y-x == (p-1)*s for x,y,s in zip(a,b,slope))
            for h in range(2,p+2):
                v = [x+(h-2)*s for x,s in zip(a,slope)]
                delta = disc(v)
                cases += 1
                if delta < 0:
                    print("  COUNTEREXAMPLE:", r, axis, p, h, v, delta, flush=True)
                    found = True
                    break
            if found:
                break
        print("  integer cases checked:", cases, "negative found:", found)
```
