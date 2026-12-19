```python
from collections import Counter
from fractions import Fraction
from math import comb

# Try to replace the entire finite-box trace lookup by one reproducible
# second-moment certificate. Every admission has at least h+1 neighbor
# hits, hence at least binom(h+1,2) unordered pairs of neighbor hits.
overall = Counter()
for r in range(1, 10):
    k, L = 3*r+3, 3*r+5
    B = ((1 << L)-1) ^ (1 << r) ^ (1 << (2*r+2))
    stats, unsettled = Counter(), []
    worst = None
    for h in range(r, 2*(k+10)):
        for m in range(max(L, 2*h+1), L+2*h+1):
            if m-k <= h:
                stats["no admissions by complement size"] += 1
                continue
            mask = (1 << m)-1
            def rot(s):
                s %= m
                return ((B << s) & mask) | (B >> (m-s))
            ds = [(rot(s) & ~B).bit_count() for s in range(1, 2*h+1)]
            N, D = 1, 0
            for d in ds[:h]:
                N *= ((1 << d)-1)**2
                D += 2*d
            # Lower bound R/base = N/2^D or greater, by Harris.
            # Count pairs in [-h,h] at distance s after removing 0.
            E = sum((2*h+1-s-2*(s <= h)) * (1 << (k-d))
                    for s, d in enumerate(ds, 1))
            den = comb(h+1, 2) << k
            bound = Fraction(E << D, den*N)
            if bound < 1:
                kind = "all pairs"
            else:
                # Discount pairs that occur together with an anchor hit.
                V = [rot(s) for s in range(-h, h+1) if s]
                W = 0
                for i, x in enumerate(V):
                    for y in V[:i]:
                        z = x | y
                        W += ((1 << (3*k-z.bit_count()))
                              - (1 << (3*k-(z|B).bit_count())))
                bound = Fraction(W << D, (comb(h+1, 2) << (2*k))*N)
                kind = "outsider pairs" if bound < 1 else "unsettled"
            stats[kind] += 1
            if kind == "unsettled":
                unsettled.append((m,h))
            if worst is None or bound > worst[0]:
                worst = (bound, (m,h))
    overall.update(stats)
    print("r", r, dict(stats), "worst upper/lower", str(worst[0]),
          "at (m,h)", worst[1], "unsettled", unsettled[:50], flush=True)
print("totals", dict(overall))

# Integer endpoints used in the two infinite-range estimates:
# sum(q_s) <= 1/4 + (5r+26)/2^r for r>=10 and h<2(k+10).
Q = Fraction(1,4) + Fraction(76, 1 << 10)
print("moderate h: admissions/base <=", Q, "removals/base >=", 1-2*Q)
# For k>=6, h>=2(k+10): h*(1/2-2/k)-(k-1) >= 7-40/k.
print("large h: minimum exponent margin", 7-Fraction(40,6),
      "; (7/8)^4 =", Fraction(7,8)**4)
```
