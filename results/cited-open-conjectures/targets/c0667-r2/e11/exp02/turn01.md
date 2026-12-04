```python
from collections import Counter, defaultdict
from functools import cmp_to_key, lru_cache
from itertools import combinations
import sympy as sp

t = sp.symbols("t")
T = sp.Poly(t, t, domain=sp.ZZ)
ONE = T**0
ZERO = ONE - ONE
size, children, P, B, F = [], [], [], [], []

def branches(remaining, first, stop):
    if remaining == 0:
        yield ()
        return
    for i in range(first, stop):
        if size[i] > remaining:
            break
        for tail in branches(remaining - size[i], i, stop):
            yield (i,) + tail

# P=q^h chi_H, B=q^(h-1) chi_(H-u), F=P-tB, with t=q^2.
for h in range(1, 12):
    stop = len(size)
    for ch in branches(h - 1, 0, stop):
        b, u = ONE, ZERO
        for j in ch:
            u, b = u * P[j] + b * B[j], b * P[j]
        f = b - T * u
        size.append(h)
        children.append(ch)
        B.append(b)
        F.append(f)
        P.append(f + T * b)
assert list(Counter(size).values()) == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842]

@lru_cache(None)
def first_interval(f, bits):
    roots = f.intervals(inf=0, sup=1, eps=sp.Rational(1, 2**bits))
    return next(((a, b) for (a, b), _ in roots if a != 1 and b != 0), None)

def compare_first_roots(f, g):
    if f == g:
        return 0
    bits = 24
    while True:
        a, b = first_interval(f, bits)
        c, d = first_interval(g, bits)
        if b < c:
            return -1
        if d < a:
            return 1
        bits *= 2

@lru_cache(None)
def physical_factor(poly):
    factors = [f for f, _ in poly.factor_list()[1] if first_interval(f, 24)]
    return min(factors, key=cmp_to_key(compare_first_roots)) if factors else None

eligible, physical = Counter(), Counter()
buckets = defaultdict(list)
for i, ch in enumerate(children):
    if size[i] < 4 or len(ch) < 2:
        continue
    eligible[size[i]] += 1
    assert F[i].TC() == 1 and F[i].degree() == size[i] - 1 and F[i].LC() == 1 - len(ch)
    # xI-A_H-q ee' decreases strictly from positive definite as q increases.
    # Its first singularity is the Perron crossing, strictly above rho(H).
    # All later crossings have x <= rho(H) by rank-one interlacing.
    f = physical_factor(F[i])
    if f is not None:
        assert not B[i].rem(f).is_zero and not F[i].diff().rem(f).is_zero
        buckets[f].append(i)
        physical[size[i]] += 1

groups = []
for f, ids in buckets.items():
    if len(ids) < 2:
        continue
    m = f.set_domain(sp.QQ)
    classes = defaultdict(list)
    for i in ids:
        # At resonance d(chi_H/chi_(H-u))/dx = t/(t-1) * (1+2F'/B).
        residue = (F[i].diff().set_domain(sp.QQ) * B[i].set_domain(sp.QQ).invert(m)).rem(m)
        classes[tuple(residue.all_coeffs())].append(i)
    if len(classes) > 1:
        groups.append((f, list(classes.values())))

def pair_count(classes):
    return sum(len(a) * len(b) for a, b in combinations(classes, 2))

groups.sort(key=lambda entry: min(i for c in entry[1] for i in c))
npairs = sum(pair_count(c) for _, c in groups)
print("order, eligible rooted caps, physical caps:",
      [(h, eligible[h], physical[h]) for h in range(4, 12)])
print("distinct physical energies:", len(buckets),
      "shared by >=2 rooted caps:", sum(len(ids) >= 2 for ids in buckets.values()))
print("derivative-mismatch energies:", len(groups), "unordered pairs:", npairs,
      "finite marked joins:", 21 * npairs)
print("rational-t mismatch pairs:", sum(pair_count(c) for f, c in groups if f.degree() == 1))
for f, c in groups[:100]:
    print("factor:", f.as_expr(), "cap IDs grouped by equal derivative:", c)
if len(groups) > 100:
    print("Additional groups not printed:", len(groups) - 100)
```
