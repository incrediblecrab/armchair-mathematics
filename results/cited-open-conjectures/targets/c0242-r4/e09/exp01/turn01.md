```python
from math import gcd
from mpmath import iv

iv.dps = 45
T = 8190  # N=n-3 at the first requested dimension
survivors = []
cutoffs = {}

for m in range(2, 97):
    h = m // 2
    chord = [iv.mpf(0)] + [2 * iv.sin(iv.pi * j / m) for j in range(1, h + 1)]
    def c(j):
        j %= m
        return chord[min(j, m-j)]

    orbits = {}
    for j in range(1, m):
        orbits.setdefault(gcd(j, m), []).append(j)
    peak = {g: max(min(j, m-j) for j in orb) for g, orb in orbits.items()}
    for g, orb in orbits.items():
        r = peak[g]
        # An integer mask is either inactive on a whole orbit or active everywhere on it.
        possible = sorted((j for j in range(1, m) if peak[gcd(j, m)] <= r),
                          key=lambda j: (-min(j, m-j), j))
        top, tail = possible[:4], possible[4:]
        if not tail:
            cutoffs[m, r] = 0
            continue
        d = len(orb)
        bounds = []
        for i in top:
            if gcd(i, m) != g:
                continue
            roots = [j for j in top if j != i]
            den = iv.mpf(1)
            for j in roots:
                den *= c(i-j)
            B = iv.mpf(0)
            for s in tail:
                a = iv.mpf(m)/2
                for j in roots:
                    a *= c(s-j)
                B += (a/den) * (c(s)/c(i))**T
            slope = (iv.log(c(i)/c(tail[0]))
                     if min(i,m-i) != min(tail[0],m-tail[0]) else iv.mpf(0))
            bounds.append((iv.log(B), slope))

        # Each isolated |A_i| <= B_i exp[-slope_i (N-T)].
        # Bound the product of the other conjugates by Parseval and AM-GM.
        best = None
        for mask in range(1, 1 << len(bounds)):
            chosen = [b for k, b in enumerate(bounds) if mask >> k & 1]
            rem = d - len(chosen)
            lognorm = (iv.mpf(rem)/2 * iv.log(iv.mpf(m*m)/(4*rem))
                       if rem else iv.mpf(0))
            for a, _ in chosen:
                lognorm += a
            slope = sum((b for _, b in chosen), iv.mpf(0))
            if lognorm.b < 0:
                best = T-1
                break
            if slope.a > 0:
                # A nonzero algebraic integer has absolute norm >= 1.
                ub = int((T + lognorm/slope).b)
                best = ub if best is None else min(best, ub)
        assert best is not None
        cutoffs[m, r] = best
        if best >= T:
            survivors.append((m, r, m//g, best+3))

print("leading-orbit cases:", len(cutoffs))
print("surviving (period, leading frequency, cyclotomic order, last possible n):")
print(survivors)
last = {}
for m, r, order, n in survivors:
    last[m] = max(last.get(m, 8192), n)
print("remaining periods:", len(last), "period/dimension pairs:",
      sum(n-8192 for n in last.values()))
```
