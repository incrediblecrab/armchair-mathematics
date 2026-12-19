```python
from math import isqrt, lcm
from fractions import Fraction

def F(n):
    r = isqrt(24*n - 23)
    return (r + 5)//6 + (r + 1)//6

def ceildiv(n, d):
    return (n + d - 1)//d

# Cross-check F against the definition, counting actual square terms.
hits = 0
for n in range(1, 1024):
    x = 1 + 24*(n - 1)
    hits += isqrt(x)**2 == x
    assert F(n) == hits

# Verify the two disjoint index-class covers for every intercept and
# admissible step modulo the relevant period. Zero is included.
splits = [
    ("odd step", 2, ((8, 1), (4, 0))),
    ("3 does not divide step", 3, ((3, 1), (9, 0))),
]
for label, p, classes in splits:
    period = lcm(*(d for d, _ in classes))
    squares = {i*i % period for i in range(period)}
    cases = 0
    for q in range(period):
        if q % p == 0:
            continue
        for a in range(period):
            parts = []
            for d, target in classes:
                indices = {i for i in range(period) if (a + q*i) % d == target}
                assert len({i % d for i in indices}) == 1
                parts.append(indices)
            assert parts[0].isdisjoint(parts[1])
            assert parts[0] | parts[1] == {
                i for i in range(period) if (a + q*i) % period in squares
            }
            cases += 1
    print(label, "verified modular cases:", cases)

def bound(n, classes):
    return sum(F(ceildiv(n, d)) for d, _ in classes)

for label, _, classes in splits:
    gaps = {}
    for n in range(53, 1024):
        assert all(6 <= ceildiv(n, d) < n for d, _ in classes)
        gaps[n] = F(n) - bound(n, classes)
    worst = min(gaps.values())
    tightest = [n for n, gap in gaps.items() if gap == worst]
    print(label, "lengths:", len(gaps), "violations:",
          [n for n, gap in gaps.items() if gap < 0],
          "minimum F-bound:", worst, "attained at:", tightest)

print("N, benchmark, winning threshold, odd-step bound, 3-free bound")
for n in (57, 70, 77):
    print(n, F(n), F(n) + 1, *(bound(n, c) for _, _, c in splits))

# Tail certificates, all rational or integral.
# 3F(n)-r depends only on r mod 6; 24*ceil(N/d)-23 <= 24*N/d
# follows from d*ceil(N/d)-N <= d-1 and 24*(d-1) <= 23*d.
errors = [3*((r+5)//6 + (r+1)//6) - r for r in range(6)]
print("3F-r by r mod 6:", errors)
assert min(errors) >= -1 and max(errors) <= 3
for _, _, classes in splits:
    assert all(24*(d-1) <= 23*d for d, _ in classes)

# For r >= r0, 24N < (r+1)^2+23 <= (r+2)^2.
r0 = isqrt(24*1024 - 23)
assert 2*r0 + 3 >= 23
for (_, _, classes), caps in zip(splits, [
    (Fraction(3, 8), Fraction(1, 2)),
    (Fraction(7, 12), Fraction(1, 3)),
]):
    products = [d*c*c for (d, _), c in zip(classes, caps)]
    assert min(products) >= 1 and max(products) > 1
    assert sum(caps) <= Fraction(11, 12)
    print("reciprocal-root caps:", caps, "sum:", sum(caps))

# Saving sqrt(24N)/36 > 4 absorbs the two upper +1's and lower -2.
assert 24*1024 > (36*4)**2
print("tail cutoff certificate:", 24*1024, ">", (36*4)**2)
print("odd-root square residues mod 8:", sorted({r*r % 8 for r in (1, 3, 5, 7)}))
```
