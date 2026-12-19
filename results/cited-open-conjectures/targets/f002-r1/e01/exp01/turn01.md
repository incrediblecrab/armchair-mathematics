```python
from collections import defaultdict
from itertools import combinations, product

for n in (4, 5):
    pairs = list(combinations(range(n), 2))
    rho = tuple(range(n - 1, -1, -1))
    choices = []
    for bits in product((0, 1), repeat=len(pairs)):
        a = [0] * n
        for pair, bit in zip(pairs, bits):
            a[pair[bit]] += 1
        choices.append((a, sum(bits)))

    families = ties = odd_terms = positive = zero = negative = 0
    first = None
    for gaps in product(range(2, n + 1), repeat=n - 1):
        lam = tuple(sum(gaps[i:]) for i in range(n))
        families += 1
        counts = defaultdict(lambda: [0, 0])
        for a, k in choices:
            b = tuple(x + y for x, y in zip(lam, a))
            if len(set(b)) != n:
                ties += 1
                continue
            parity = sum(b[i] < b[j] for i, j in pairs) % 2
            mu = tuple(x - y for x, y in zip(sorted(b, reverse=True), rho))
            counts[mu, k][parity] += 1
            odd_terms += parity

        for (mu, k), (p, m) in counts.items():
            positive += p > m
            zero += p == m
            negative += p < m
            if p < m and first is None:
                polynomial = [u - v for u, v in
                              (counts.get((mu, j), (0, 0)) for j in range(len(pairs) + 1))]
                first = dict(lam=lam, mu=mu, k=k, plus=p, minus=m,
                             coefficients_from_degree_zero=polynomial)

    print(dict(n=n, families=families, choices_examined=families * len(choices),
               ties=ties, odd_terms=odd_terms, positive_bins=positive,
               cancelled_bins=zero, negative_bins=negative, first_negative=first))
```
