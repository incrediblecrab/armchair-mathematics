```python
from math import gcd
from itertools import product

# Look for a witness independent of all three slopes: local index sums
# q1=q2=q3=0, q0=-hR, where R is the number selected on the right.
def contains(c, k, r, n):
    lo = k*(k-1)//2
    return (r-lo) % n <= k*(c-k)

for n in (9, 15, 21, 25, 27, 33, 39):
    h = n//2
    catalog = []
    for k1, k2, k3 in product(range(h+1), range(h+2), range(h+1)):
        R = k2+k3
        k0 = n-R-k1
        if not 0 <= k0 <= h:
            continue
        if (contains(h, k0, -h*R, n) and contains(h, k1, 0, n)
            and contains(h+1, k2, 0, n) and contains(h, k3, 0, n)):
            catalog.append((R, k1, k3))
    for g in range(3, n, 2):
        if n%g or (g-2)*(n//g-1) >= 14:
            continue
        tested = missed = 0
        first = None
        for u0, u1 in product(range(g, n, g), repeat=2):
            if gcd(n, u0, u1) != g:
                continue
            good = set()
            for R, k1, k3 in catalog:
                v = -u0*k1-u1*k3
                a = gcd(R, n)
                if v%a:
                    continue
                m = n//a
                b0 = (v//a * pow(R//a, -1, m)) % m
                good.update(range(b0, n, m))
                if len(good) == n:
                    break
            tested += n
            missed += n-len(good)
            if first is None and len(good) < n:
                first = (u0, u1, min(set(range(n))-good))
        print(f"{n=} {g=} tested={tested} slope_independent={tested-missed} unresolved={missed} first={first}")
```
