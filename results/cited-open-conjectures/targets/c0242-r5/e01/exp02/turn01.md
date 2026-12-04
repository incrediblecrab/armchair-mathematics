```python
from math import comb, factorial, isqrt
from functools import lru_cache
from collections import Counter

counts = Counter()
first_hits = []
solutions = []
largest_crossing = (0, 0, 0)

for a in range(1, 129):
    A = a*a
    first_b = 2*(isqrt(2*A)//2 + 1)
    stop_b = 3*A
    m_min = 4096 + (a % 2)
    kind = "layers" if a % 2 else "jumps"

    @lru_cache(None)
    def ratio(m):
        return comb(m, a), comb(m+a, a)

    upper = None
    for b in range(first_b, stop_b, 2):
        B = b*b
        lower = max(m_min, b)

        def residual(m):
            p, q = ratio(m)
            return 2*(B-A)*p - B*q

        at_lower = residual(lower)
        if at_lower > 0:
            # The target B/(2(B-A)) decreases as b increases,
            # while the admissible lower endpoint never decreases.
            counts[kind, "already above at lower endpoint"] += len(range(b, stop_b, 2))
            break
        if at_lower == 0:
            upper = lower
        else:
            if upper is None:
                upper = 2*lower
                while residual(upper) < 0:
                    upper *= 2
            assert upper > lower and residual(upper) >= 0
            if residual(upper-1) >= 0:
                lo, hi = lower, upper-1
                while hi-lo > 1:
                    mid = (lo+hi)//2
                    if residual(mid) < 0:
                        lo = mid
                    else:
                        hi = mid
                upper = hi

        m = upper
        largest_crossing = max(largest_crossing, (2*m + (a % 2 == 0), a, b))
        if residual(m) != 0:
            counts[kind, "strict overshoot after bisection"] += 1
            continue

        counts[kind, "first equality"] += 1
        first_hits.append((a, b, m))
        p, q = ratio(m)
        if B*comb(m, b)*q == A*p*comb(m+b, b):
            from fractions import Fraction
            ra = Fraction(p, q)
            rb = Fraction(comb(m, b), comb(m+b, b))
            moments = [int(j == 0) - ra*((-a)**j+a**j) + rb*((-b)**j+b**j)
                       for j in range(5)]
            assert moments == [0, 0, 0, 0, A*B]
            solutions.append((a, b, m, moments))
    ratio.cache_clear()

expected = sum(len(range(2*(isqrt(2*a*a)//2+1), 3*a*a, 2)) for a in range(1, 129))
assert sum(counts.values()) == expected
print("a<=128, pair count:", expected, "breakdown:", sorted(counts.items()))
print("largest (crossing dimension,a,b):", largest_crossing)
print("first equalities:", first_hits, "solutions:", solutions)

# Both equalities force R_b=A/[2(b-a)(b+a)], which has no prime
# factor above 2b in numerator or denominator. Test the constants
# for excluding the complementary case m<3b, where R_b<(5/7)^(b/2).
print("outer-radius tail base and induction:",
      2*128**2*5**64 < 7**64, 5*130**2 < 7*128**2)

# Independent elementary smoothness bound: if all 2b consecutive
# factors m-b+1,...,m+b are 2b-smooth, remove one maximal-valuation
# term per prime. The remaining product divides (2b-1)!.
primes = [p for p in range(2, 513) if all(p%d for d in range(2, isqrt(p)+1))]
exceptions = [b for b in range(2, 256, 2)
              if (4097-b)**(2*b-sum(p<=2*b for p in primes)) <= factorial(2*b-1)]
print("small-radius smoothness-bound exceptions:", exceptions)
print("large-radius exponential-bound base:", 5**14 > 2**14 * 2 * 16**4)
```
