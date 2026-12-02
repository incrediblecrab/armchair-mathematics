```python
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, prod
from sympy import factorint

def histogram(w):
    counts = Counter()
    triples = list(product("01", repeat=3))
    # Gap indices count retained symbols preceding each inserted bit.
    # A nondecreasing gap triple (i,j,k) gives omitted positions
    # (i,j+1,k+2), zero-based, bijectively even when gaps coincide.
    for i, j, k in combinations_with_replacement(range(len(w) + 1), 3):
        p, q, r, s = w[:i], w[i:j], w[j:k], w[k:]
        for b, c, d in triples:
            counts[p + b + q + c + r + d + s] += 1
    h = Counter(counts.values())
    mass = sum(m * freq for m, freq in h.items())
    assert mass == 8 * comb(len(w) + 3, 3)
    print("mass", mass, "histogram", sorted(h.items()))
    return h

y, a = "01" * 16 + "10" * 16, "01" * 32
hy, ha = histogram(y), histogram(a)

exponents = Counter()
for m in hy.keys() | ha.keys():
    for prime, power in factorint(m).items():
        exponents[int(prime)] += int(power) * m * (hy[m] - ha[m])
print("signed prime exponents", sorted((p, e) for p, e in exponents.items() if e))

N = prod(p**e for p, e in exponents.items() if e > 0)
D = prod(p**(-e) for p, e in exponents.items() if e < 0)

def Q(h):
    return prod(m**(m * freq) for m, freq in h.items())

assert Q(hy) * D == Q(ha) * N
print("bit lengths", N.bit_length(), D.bit_length(), "N < D", N < D)
```
