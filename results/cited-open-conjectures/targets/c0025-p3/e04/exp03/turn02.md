```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial, prod

# If H contains an 11-cycle a and a double transposition d, transitivity
# lets us conjugate d in H to fix the fixed point of a. On the other
# letters a is translation by 1 mod 11. Test every possible support of d.
hist = Counter()
for support in combinations(range(11), 4):
    S = set(support)
    good = sum(len(S & {(x+i) % 11 for x in S}) == 1 for i in range(1, 11))
    hist[good] += 1
assert sum(hist.values()) == 330 and min(hist) > 0
print("4-subsets by number of shifts giving overlap one:", sorted(hist.items()))

# Two double transpositions with support overlap one have a 3-cycle as
# their commutator. Jordan therefore forbids their coexistence in H.
# Type (6,4,1,1) has a double transposition as its sixth power.
def parts(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n+1):
        for rest in parts(n-k, k):
            yield (k,) + rest

def mass(t):
    z = prod(k**m * factorial(m) for k, m in Counter(t).items())
    return Fraction(2, z)  # both halves together, if split

def jordan(t, n):
    return any(p <= n-3 and t.count(p) == 1 and
               all(k == p or k % p for k in t)
               for p in (3, 5, 7, 11, 13))

bounds = {}
for n in range(8, 17):
    even = [t for t in parts(n) if (n-len(t)) % 2 == 0]
    assert sum(map(mass, even)) == 1
    lower = sum(mass(t) for t in even if jordan(t, n))
    if n == 12:
        alternatives = [(1, 11), (1, 1, 4, 6)]
        assert all(t in even and not jordan(t, n) for t in alternatives)
        print("n=12 prime sieve:", lower,
              "disjoint alternative masses:", list(map(mass, alternatives)))
        lower += min(map(mass, alternatives))
    bounds[n] = lower
print("certified bounds by degree:", {n: str(v) for n, v in bounds.items()})
print("minimum:", min(bounds.values()), "degrees:",
      [n for n, v in bounds.items() if v == min(bounds.values())])
assert min(bounds.values()) == Fraction(5824, 20160) == Fraction(13, 45)
print("minimum minus target:", min(bounds.values()) - Fraction(89, 325))
```
