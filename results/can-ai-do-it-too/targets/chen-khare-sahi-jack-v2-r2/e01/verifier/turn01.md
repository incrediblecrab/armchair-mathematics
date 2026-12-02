```python
from collections import Counter, defaultdict
from functools import cache
from math import factorial, prod
from sympy import Matrix, Rational, diag, eye

n = 6

def partitions(d, cap):
    if d == 0:
        yield ()
    for k in range(min(d, cap), 0, -1):
        for tail in partitions(d-k, k):
            yield (k,) + tail

parts = {d: list(partitions(d, d)) for d in range(1, 7)}

def dominates(a, b):
    return sum(a) == sum(b) and all(sum(a[:k]) >= sum(b[:k])
                                    for k in range(1, n+1))

# [x^u] p_rho, by choosing which variable supplies the last power sum.
@cache
def coeff(u, rho):
    if not rho:
        return int(not any(u))
    k = rho[-1]
    return sum(coeff(u[:i] + (v-k,) + u[i+1:], rho[:-1])
               for i, v in enumerate(u) if v >= k)

def z(rho):
    return prod(k**m * factorial(m) for k, m in Counter(rho).items())

def normalized_jacks(d, t):
    shapes = parts[d]
    C = Matrix([[coeff(a, r) for r in shapes] for a in shapes])
    monomials = C.inv()  # columns are m_a in power-sum coordinates
    H = diag(*(z(r) / t**len(r) for r in shapes))
    at_ones = Matrix([[n**len(r) for r in shapes]])
    orth, normalized = [], {}
    for j in reversed(range(len(shapes))):
        v = monomials[:, j]
        for u, Hu, norm in orth:
            v -= (v.dot(Hu) / norm) * u
        mono = C*v
        assert mono[j] == 1
        assert all(not c or dominates(shapes[j], a) for a, c in zip(shapes, mono))
        assert all(v.dot(Hu) == 0 for _, Hu, _ in orth)
        Hv = H*v
        orth.append((v, Hv, v.dot(Hv)))
        normalized[j] = v / (at_ones*v)[0]
    return Matrix.hstack(*(normalized[j] for j in range(len(shapes))))

schur = {d: normalized_jacks(d, Rational(1)) for d in parts}
jack = normalized_jacks(6, Rational(3, 2))
order = ["".join(map(str, a)) for a in parts[6]]
assert order == "6 51 42 411 33 321 3111 222 2211 21111 111111".split()
weights = Matrix([[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 0]])
dual = weights * schur[6].inv()
L_p = dict(zip(parts[6], dual))
a, b = (3, 3), (3, 2, 1)
print("prefix differences:", [sum(a[:k])-sum(b[:k]) for k in range(1, 7)])
print("L(p_rho), in order:", list(dual))
va, vb = ((dual*jack[:, parts[6].index(s)])[0] for s in (a, b))
print("L(B_33), L(B_321), difference:", va, vb, va-vb)

# Include every strict dominance pair; mark covers for a separate count.
generators = []
for d, shapes in parts.items():
    def add(v, is_diff, is_cover_or_single):
        generators.append((d, is_diff, is_cover_or_single,
                           {r: c for r, c in zip(shapes, v) if c}))
    for i, s in enumerate(shapes):
        add(schur[d][:, i], 0, True)
        for j, r in enumerate(shapes):
            if s != r and dominates(s, r):
                cover = not any(h not in (s, r) and dominates(s, h) and dominates(h, r)
                                for h in shapes)
                add(schur[d][:, i] - schur[d][:, j], 1, cover)

def multiply(f, g):
    out = defaultdict(int)
    for r, c in f.items():
        for s, e in g.items():
            out[tuple(sorted(r+s, reverse=True))] += c*e
    return {r: c for r, c in out.items() if c}

stats = defaultdict(list)
def enumerate_products(left, start, f, num_diff, covers_only):
    if left == 0:
        value = sum(c*L_p[r] for r, c in f.items())
        stats["all", num_diff].append(value)
        if covers_only:
            stats["covers", num_diff].append(value)
        return
    for i in range(start, len(generators)):
        d, diff, cover, g = generators[i]
        if d > left:
            break
        enumerate_products(left-d, i, multiply(f, g), num_diff+diff, covers_only and cover)

enumerate_products(6, 0, {(): 1}, 0, True)
print("scope, #difference factors: count, #negative, #zero, least positive")
for key, values in sorted(stats.items()):
    print(key, len(values), sum(1 for v in values if v < 0), values.count(0),
          min((v for v in values if v > 0), default=None))
```
