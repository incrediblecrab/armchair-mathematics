```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb
from fractions import Fraction
import sympy as sp

C = 24
M = sp.Symbol("M")

def width_mask(w, r):
    return sum(1 << s for s in range(w + 1)
               if ((r - w) & ((w + s) | (w - s))) == 0)

cases = defaultdict(list)
empty = total = 0
for c in range(4, C + 1):
    period = 1 << (2*c).bit_length()
    for r in range(period):
        masks = {w: width_mask(w, r) for w in range(2, c + 1)}
        for a, b in combinations(range(2, c), 2):
            u = masks[a] ^ masks[b] ^ masks[c]
            total += 1
            if u:
                cases[u].append((a, b, c, r, period))
            else:
                empty += 1
print("c_max, triples, triple-residue cases, empty cases, distinct nonempty masks:",
      C, comb(C-1, 3), total, empty, len(cases), flush=True)

def mul_linear(p, h):
    return [a + h*b for a, b in zip([0] + p, p + [0])]

@cache
def basis(t, d, s):
    # Cleared R_s divided by (M)_falling_t and by prod_{i=d+1}^c(M+i).
    p = [1]
    for i in range(t, s):
        p = mul_linear(p, -i)
    for i in range(s + 1, d + 1):
        p = mul_linear(p, i)
    return p

def poly(ascending):
    return sp.Poly.from_list(ascending[::-1], M, domain=sp.ZZ)

@cache
def integer_roots(descending):
    g = sp.Poly.from_list(list(descending), M, domain=sp.ZZ)
    return tuple(sorted(int(x) for x in g.ground_roots() if x.is_Integer))

stats = Counter()
root_freq = Counter()
largest = None
hits = []
sanity = 0
for mask, classes in cases.items():
    d = mask.bit_length() - 1
    support = [s for s in range(d + 1) if mask >> s & 1]
    t = support[0]
    p0, p2 = [0]*(d-t+1), [0]*(d-t+1)
    for s in support:
        k = (1 if s == 0 else 2) * (-1)**s
        for i, v in enumerate(basis(t, d, s)):
            p0[i] += k*v
            p2[i] += k*s*s*v
    P, Q = poly(p0), poly(p2)
    if sanity < 40:
        x = C + 3
        den = comb(2*x, x)
        for j, H in [(0, P), (2, Q)]:
            direct = sum((1 if s == 0 else 2)*(-1)**s*s**j*comb(2*x, x+s)
                         for s in support)
            scale = Fraction(1)
            for i in range(1, d+1):
                scale *= x+i
            for i in range(t):
                scale /= x-i
            assert H.eval(x) == Fraction(direct, den)*scale
        sanity += 1
    G = P.gcd(Q).primitive()[1]
    stats["constant" if G.degree() == 0 else "nonconstant"] += 1
    if G.degree() == 0:
        continue
    for m in integer_roots(tuple(G.all_coeffs())):
        root_freq[m] += 1
        if m > d and (largest is None or m > largest[0]):
            largest = (m, support, classes[0], G.as_expr())
        if m <= 4096:
            continue
        stats["mask-roots above 4096 before residue check"] += 1
        for a, b, c, r, period in classes:
            if m <= c or m % period != r:
                continue
            assert mask == width_mask(a, m) ^ width_mask(b, m) ^ width_mask(c, m)
            moments = []
            R = Fraction(1)
            for s in range(d + 1):
                if mask >> s & 1:
                    k = (1 if not s else 2) * (-1)**s
                    moments.append((k * R, k*s*s * R))
                R *= Fraction(m-s, m+s+1)
            A = tuple(map(sum, zip(*moments)))
            assert A == (0, 0)
            hits.append((a, b, c, m, support, A))
print("Reduced gcd counts (per distinct mask):", dict(stats))
print("Integer common roots and mask counts:", sorted(root_freq.items()))
print("Largest root strictly beyond actual support radius (before congruence):", largest)
print("Admissible hits:", len(hits), hits[:5])
```
