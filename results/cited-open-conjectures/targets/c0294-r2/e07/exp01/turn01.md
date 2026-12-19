```python
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb

def score(d):
    m = min(d, 12 - d)
    return max(0, 5 - m) + max(0, 3 - m)

def convolve(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out

triples = list(combinations(range(5), 3))
scores = {}
for a in combinations_with_replacement(range(6), 4):
    if sum(a) != 10:
        continue
    p = [1]
    draws = []
    for z in a:
        q = [comb(z, j) * comb(5 - z, 3 - j) for j in range(4)]
        p = convolve(p, q)
        draws.append([sum(i < z for i in triple) for triple in triples])
    direct = [0] * 13
    for ds in product(*draws):
        direct[sum(ds)] += 1
    assert direct == p and sum(p) == 10**4
    numerator = sum(n * score(d) for d, n in enumerate(p))
    scores[a] = Fraction(numerator, 10**4)
    print("profile", a, "score numerator / 10000:", numerator)

best = max(scores.values())
print("profiles:", len(scores), "maximum:", best,
      "maximizers:", [a for a, e in scores.items() if e == best])

# Check every distribution of the smaller cut side and deleted vertices
# over the five classes. A missing-direction degree can count only an
# internal arc of that side or an arc to/from a deleted vertex.
for t in range(3):
    minima = {}
    for a in product(range(4), repeat=5):
        s = sum(a)
        if not 1 <= s <= (15 - t) // 2:
            continue
        internal = comb(s, 2) - sum(comb(z, 2) for z in a)
        for b in combinations_with_replacement(range(5), t):
            deleted = [b.count(i) for i in range(5)]
            if any(x + y > 3 for x, y in zip(a, deleted)):
                continue
            cap = internal + s*t - sum(x*y for x, y in zip(a, deleted))
            lb = max(0, 5*s - cap) + max(0, 3*s - cap)
            minima[s] = min(minima.get(s, lb), lb)
    print("deleted:", t, "cut score lower bounds by side size:", sorted(minima.items()))
    assert min(minima.values()) >= 4

ew = 25 * Fraction(3, 5) * best
good = 1 - ew / 4
print("E[W] upper bound:", ew, "P(W<=3) lower bound:", good,
      "certified 3-strong sets:", good * comb(5, 3)**5)
```
