```python
from collections import Counter
from functools import lru_cache
from math import isqrt

D = 1 << 160
M = 10**6

@lru_cache(maxsize=100000)
def weight(product):
    a = isqrt(D * D // product)
    return a, a + int(a * a * product != D * D)

def randic(k, t, h, kind):
    # t+1 vertices per group, h groups on each side.
    groups = [(t, t + 1)] if kind == "clique" else [(t, 1), (1, t)]
    b = 2*t if kind == "clique" else t+1  # line degree of each F-edge
    spokes = Counter({k: 1})
    spokes[k-1] += k-1-h*(t+1)
    pairs = Counter({k*k: 1})  # bridge between the shared-leaf spokes
    for degree, count in groups:
        a = k-1+degree
        spokes[a] += h*count
        pairs[a*b] += 2*h*count*degree
        pairs[b*b] += h*count*degree*(degree-1)
    classes = list(spokes.items())
    for i, (a, count) in enumerate(classes):
        pairs[a*a] += count*(count-1)
        for c, other in classes[:i]:
            pairs[a*c] += 2*count*other
    lo = hi = 0
    for product, count in pairs.items():
        l, u = weight(product)
        lo += count*l
        hi += count*u
    return lo, hi  # exact enclosure [lo/D, hi/D]

def test(k, t, h, kind):
    lo, hi = randic(k, t, h, kind)
    p, A = (2*t, 2*t*h*(t+1)) if kind == "clique" else (t+1, 4*t*h)

    def above(n, m):
        # Is n/m strictly above lambda_2+1? Clear positive denominators.
        if n <= p*m:
            return False
        x = n-k*m
        return (x*x+(k+1)*x*m+m*m)*(n-p*m) > A*m**3

    if not above(lo, D):
        print("SIGN ALERT", kind, k, t, h, lo, hi, D, "upper above root:", above(hi, D))
        raise SystemExit

    # Compare with the fixed-(t,h), large-k limiting gap.
    c, e = (h*(t*t-1), 2) if kind == "clique" else (h*t*(t-1), t+1)
    exceeds_limit = above(e*lo-c*D, e*D)
    return lo, hi, above, exceeds_limit

for kind in ("clique", "star"):
    cases = {(k,t,h) for k in range(4,101) for t in range(2,k-1)
             for h in range(1,(k-1)//(t+1)+1)}
    for k in (1000, 10**6, 10**9):
        for t in (2, 3, 7, isqrt(k), k//2, k-2):
            cap = (k-1)//(t+1)
            cases.update((k,t,h) for h in {1, max(1,cap//2), cap})
    best = None
    exceeds = 0
    for k, t, h in sorted(cases):
        lo, hi, above, flag = test(k,t,h,kind)
        exceeds += flag
        sample = t == 2 and h == 1 and k in (4, 100, 1000, 10**6, 10**9)
        if not sample and best is not None and above(M*lo-(best+1)*D, M*D):
            continue
        a, b = 0, M*(k+h*t*(t+1))
        while b-a > 1:
            mid = (a+b)//2
            if above(M*lo-mid*D, M*D):
                a = mid
            else:
                b = mid
        assert not above(M*hi-b*D, M*D), "raise interval precision"
        if best is None or a < best:
            best, where = a, (k,t,h)
        if sample:
            print(kind, (k,t,h), "gap in millionths:", (a,b))
    print(kind, "strictly positive:", len(cases), "certified above fixed-parameter limit:",
          exceeds, "smallest gap in millionths:", (best,best+1), "at", where)
```
