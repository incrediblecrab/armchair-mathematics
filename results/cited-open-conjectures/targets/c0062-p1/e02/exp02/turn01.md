```python
from collections import Counter
from functools import cache
from itertools import product
import numpy as np

mu = (3, 3, 3, 2, 2, 2, 1, 1)
targets = ((6, 5, 4, 2), (7, 4, 3, 3), (5, 5, 4, 3))

@cache
def transpose(a):
    return tuple(sum(x >= j for x in a) for j in range(1, max(a, default=0) + 1))

top = transpose(mu)
assert top == (8, 6, 3)

def partitions(n, cap, length):
    if n == 0:
        yield ()
    elif length:
        for x in range(min(n, cap), 0, -1):
            for tail in partitions(n - x, x, length - 1):
                yield (x,) + tail

@cache
def dominates(a, b):
    return sum(a) == sum(b) and all(
        sum(a[:i]) >= sum(b[:i]) for i in range(1, len(b) + 1)
    )

interval = sorted((a for a in partitions(sum(mu), top[0], 4)
                   if dominates(top, a) and any(dominates(a, s) for s in targets)),
                  reverse=True)

@cache
def predecessors(a, w):
    ranges = [range(lo, hi + 1) for lo, hi in zip(a[1:] + (0,), a)]
    rest = w[:-1]
    return tuple(b for v in product(*ranges) if sum(v) == sum(rest)
                 for b in [tuple(x for x in v if x)] if dominates(b, rest))

# Integer polynomials in ascending degree; [] represents zero.
def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p

def add(p, q):
    r = p[:] + [0] * max(0, len(q) - len(p))
    for i, x in enumerate(q):
        r[i] += x
    return trim(r)

def mul(p, q):
    if not p or not q:
        return []
    return np.convolve(np.array(p, dtype=object), np.array(q, dtype=object)).tolist()

def times_bin(p, e):
    if not p:
        return []
    r = p[:] + [0] * e
    for i, x in enumerate(p):
        r[i + e] -= x
    return r

def exact_div_bin(p, e):
    if not p:
        return []
    r = p[:]
    for i in range(e, len(r)):
        r[i] += r[i - e]
    if len(r) <= e or any(r[-e:]):
        raise ArithmeticError(f"nonzero remainder dividing by 1-t^{e}")
    return r[:-e]

def factored_sum(terms):
    # Each term is p(t) times prod_e (1-t^e)^v[e], allowing negative v[e].
    terms = [(p, v) for p, v in terms if p]
    if not terms:
        return []
    keys = sorted(set().union(*(v.keys() for _, v in terms)))
    common = {e: min(v.get(e, 0) for _, v in terms) for e in keys}
    total = []
    for p, v in terms:
        for e in keys:
            for _ in range(v.get(e, 0) - common[e]):
                p = times_bin(p, e)
        total = add(total, p)
    for e, h in common.items():
        for _ in range(h):
            total = times_bin(total, e)
    for e, h in common.items():
        for _ in range(-h):
            total = exact_div_bin(total, e)
    return total

@cache
def gaussian(n, r):
    assert 0 <= r <= n
    if r == 0 or r == n:
        return [1]
    return add(gaussian(n - 1, r), [0] * (n - r) + gaussian(n - 1, r - 1))

@cache
def whittaker(a, w):
    if a == w:
        return [1]
    total = []
    for b in predecessors(a, w):
        term = whittaker(b, w[:-1])
        for i, hi in enumerate(a):
            lo = a[i + 1] if i + 1 < len(a) else 0
            bi = b[i] if i < len(b) else 0
            term = mul(term, gaussian(hi - lo, hi - bi))
        total = add(total, term)
    return total

def search(k):
    def exponents(a, i, j):
        arm, leg = a[i] - j - 1, transpose(a)[j] - i - 1
        return arm + k * (leg + 1), arm + 1 + k * leg

    @cache
    def hooks(a):
        c, cp = Counter(), Counter()
        for i, row in enumerate(a):
            for j in range(row):
                u, v = exponents(a, i, j)
                c[u] += 1
                cp[v] += 1
        return c, cp

    @cache
    def integral_branch(a, b):
        # c_a/c_b times the monic branching weight psi_{a/b}.
        v = hooks(a)[0].copy()
        v.subtract(hooks(b)[0])
        for i, row in enumerate(b):
            if a[i] == row:
                continue
            for j in range(row):
                if transpose(a)[j] == transpose(b)[j]:
                    ub, vb = exponents(b, i, j)
                    ua, va = exponents(a, i, j)
                    v.update((ub, va))
                    v.subtract((vb, ua))
        return v

    @cache
    def integral_monomial(a, w):
        if a == w:
            return factored_sum([([1], hooks(a)[0])])
        return factored_sum((integral_monomial(b, w[:-1]), integral_branch(a, b))
                            for b in predecessors(a, w))

    # U_b = c'_b(t,t^k) [P_b(t,t^k)] W_top(t).
    U = {}
    for b in interval:
        cp_b = hooks(b)[1]
        terms = [(whittaker(top, b), cp_b)]
        for a, u in U.items():
            if u and dominates(a, b):
                v = cp_b.copy()
                c_a, cp_a = hooks(a)
                v.subtract(c_a)
                v.subtract(cp_a)
                terms.append(([-x for x in mul(u, integral_monomial(a, b))], v))
        U[b] = factored_sum(terms)

    for s in targets:
        p = U[s]
        for _ in range(sum(mu)):
            p = exact_div_bin(p, 1)
        support = [i for i, x in enumerate(p) if x]
        neg = [(i, p[i]) for i in support if p[i] < 0]
        if not support:
            print("k", k, "lambda", transpose(s), "identically zero", flush=True)
            continue
        lo, hi = support[0], support[-1]
        print("k", k, "lambda", transpose(s), "support hull", (lo, hi),
              "holes", hi - lo + 1 - len(support),
              "negative count", len(neg), "first negatives", neg[:3],
              "low/high triples", p[lo:lo+3], p[-3:],
              "C(1)", sum(p), flush=True)

print("interval sizes", [sum(dominates(a, s) for a in interval) for s in targets],
      "union", len(interval), flush=True)
for k in (3, 6, 11):
    search(k)
```
