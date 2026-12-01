```python
from itertools import combinations
from math import comb, prod
import sympy as sp

# Cyclic binary Golay code of length 23, extended by an even parity bit.
g = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
octads = []
for m in range(1 << 12):
    w = 0
    for i in range(12):
        if m & (1 << i):
            w ^= g << i
    w |= (w.bit_count() % 2) << 23
    if w.bit_count() == 8:
        octads.append(tuple(i for i in range(24) if w & (1 << i)))
octads.sort()
covered = {s for block in octads for s in combinations(block, 5)}
assert len(octads) == 759
assert len(covered) == len(octads) * comb(8, 5) == comb(24, 5)

ranks = [tuple(i + 1 for i in range(5) if mask & (1 << i))
         for mask in range(32)]

def chains(n, T):
    return prod(comb(upper, lower)
                for upper, lower in zip(T[1:] + (n,), T))

uniform = [chains(24, T) for T in ranks]
def correction(h):
    return [(chains(h, T[:-1]) - comb(h, 5) * chains(5, T[:-1]))
            if 5 in T else 0 for T in ranks]

def gamma(alpha):
    beta = alpha.copy()
    for i in range(5):
        for m in range(32):
            if m & (1 << i):
                beta[m] -= beta[m ^ (1 << i)]
    return tuple(sum(beta[31 ^ S] for S in range(16)
                     if S.bit_count() == k and not (S & (S << 1)))
                 for k in range(3))

# Independent calculation from Q H* = C. Expanding by strict interior
# chains gives one factor -Q per interior flat and C-Q for the last gap.
x = sp.Poly(sp.Symbol("x"), sp.Symbol("x"))
Q = [(-1)**d * sum(x**i for i in range(d + 1)) for d in range(7)]
C = [(-x)**d for d in range(7)]
weights = []
for T in ranks:
    gaps = [v - u for u, v in zip((0,) + T, T + (6,))]
    weights.append(prod(-Q[d] for d in gaps[:-1]) *
                   (C[gaps[-1]] - Q[gaps[-1]]))

vectors = []
for label, alpha in (("uniform", uniform), ("delta8", correction(8)),
                     ("delta7", correction(7))):
    v = gamma(alpha)
    H = sum(n * w for n, w in zip(alpha, weights))
    assert H == sum(v[k] * x**k * (1+x)**(5-2*k) for k in range(3))
    vectors.append(v)
    print(label, "gamma =", v, "H* coefficients ascending =", H.all_coeffs()[::-1])

u, e, s = vectors
def coefficients(a, b):
    return tuple(U + a*E + b*S for U, E, S in zip(u, e, s))

best = None
winners = []
tested = 0
for a in range(760):
    for b in range(760-a):
        p, q, r = coefficients(a, b)
        assert min(p, q, r) > 0
        D = q*q - 4*p*r
        if best is None or D < best:
            best, winners = D, [(a, b)]
        elif D == best:
            winners.append((a, b))
        tested += 1
print("tested, min D, minimizers:", tested, best, winners)

b, c = sp.symbols("b c")
p, q, r = coefficients(759-b-c, b)
print("D with c=759-a-b:", sp.expand(q*q - 4*p*r))
for a, b in ((0, 0), (759, 0), (0, 759)):
    p, q, r = coefficients(a, b)
    print((a, b), "Gamma(-1), 16Gamma(-1/4), Gamma(0):",
          p-q+r, 16*p-4*q+r, p)
```
