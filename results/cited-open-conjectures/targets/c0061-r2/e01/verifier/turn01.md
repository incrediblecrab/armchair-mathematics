```python
from collections import Counter
from itertools import combinations, permutations

lam = (10, 8, 6, 4, 2, 0)
mu = (6, 6, 6, 4, 4, 4)
n = len(lam)
assert len(mu) == n and sum(lam) == sum(mu)
assert all(a - b >= 2 for a, b in zip(lam, lam[1:]))
pairs = list(combinations(range(n), 2))

# Expand x^lambda * product_{i<j}(x_i + t*x_j) before antisymmetrizing.
terms = Counter({(lam, 0): 1})
for i, j in pairs:
    new = Counter()
    for (b, k), count in terms.items():
        for index, degree in ((i, k), (j, k + 1)):
            c = list(b)
            c[index] += 1
            new[tuple(c), degree] += count
    terms = new
assert sum(terms.values()) == 2 ** len(pairs)

# After multiplication by the Vandermonde, only s_mu contributes
# to the monomial x^(mu+delta), and its contribution there is 1.
delta = tuple(reversed(range(n)))
target = tuple(a + d for a, d in zip(mu, delta))
even, odd = Counter(), Counter()
for p in permutations(range(n)):
    b = tuple(target[h] for h in p)
    tally = odd if sum(p[i] > p[j] for i, j in pairs) % 2 else even
    for k in range(len(pairs) + 1):
        tally[k] += terms[b, k]

print("mu+delta:", target)
print("(degree, even, odd, difference):",
      [(k, even[k], odd[k], even[k] - odd[k])
       for k in range(len(pairs) + 1) if even[k] or odd[k]])
```
