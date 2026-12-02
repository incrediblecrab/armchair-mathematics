```python
from collections import Counter
from fractions import Fraction as F
from math import factorial, gcd, prod

target = F(89, 325)

def lengths(m):
    lo = [j for j in range(3*m//2 + 1, 2*m + 1) if gcd(j, 6) == 1]
    hi = [j for j in range(2*m + 1, 3*m - 1) if j % 3]
    return lo, hi

def certificate(m):
    n = 3*m
    lo, hi = lengths(m)
    extra = [n-1] if m % 2 == 0 else []
    # Swapping the number and size of blocks leaves this product set unchanged.
    possible = {a*b for a in range(1, 4) for b in range(1, m+1)}
    js = lo + hi + extra
    assert possible.isdisjoint(js) and all(2*j > n for j in js)
    return sum((F(1, j) for j in lo + hi), F(0)) + sum(F(2, j) for j in extra)

bounds = {m: certificate(m) for m in range(2, 53)}
print("At or below target:", [(m, str(b)) for m, b in bounds.items() if b <= target])
m = min((m for m in bounds if bounds[m] > target), key=bounds.get)
print("Smallest passing B_m:", m, bounds[m], "margin:", bounds[m] - target)

# Under m -> m+12, the lower interval endpoints shift by 18 and 24,
# and the upper interval endpoints by 24 and 36. Thus the respective
# counts gain 2 and 8, making the scaled endpoint-bound deficit periodic.
def scaled_deficit(m):
    lo, hi = lengths(m)
    return F(11*m, 36) - F(len(lo), 2) - F(len(hi), 3)

worst = max(scaled_deficit(m) for m in range(2, 14))
assert worst <= F(5, 3)
print("Maximum scaled deficit over the 12 residues:", worst)
tail = F(11, 36) - F(5, 3*53)
print("Uniform bound for m >= 53:", tail, "margin:", tail - target)

# Independently count the exceptional certificate by all cycle types in A_15.
def partitions(n, least=1):
    if n == 0:
        yield ()
    for j in range(least, n+1):
        for rest in partitions(n-j, j):
            yield (j,) + rest

n = 15
order = factorial(n)//2
counts = Counter()
for p in partitions(n):
    if (n - len(p)) % 2:
        continue
    c = Counter(p)
    size = factorial(n) // prod(j**k * factorial(k) for j, k in c.items())
    counts["total"] += size
    for j in (7, 11, 13):
        if c[j]:
            counts[j] += size
    if c[7] == 2:
        counts["two 7s"] += size
    if any(c[j] for j in (7, 11, 13)):
        counts["union"] += size

assert not {7, 11, 13} & {a*b for a in range(1, 4) for b in range(1, 6)}
assert counts["total"] == order
assert counts["union"] == sum(counts[j] for j in (7, 11, 13))
for key in (7, "two 7s", 11, 13, "union"):
    print(f"A_15 {key}: {counts[key]}/{order} = {F(counts[key], order)}")
print("Exceptional certificate margin:", F(counts["union"], order) - target)
```
