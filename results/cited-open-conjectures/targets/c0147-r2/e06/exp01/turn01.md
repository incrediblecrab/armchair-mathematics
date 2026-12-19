```python
from collections import Counter, defaultdict
from itertools import combinations, product

box = (2, 3, 2)
states = list(product(*(range(b + 1) for b in box)))
zero = (0, 0, 0)
pairs = list(combinations(range(4), 2))

def operator(k):
    # W = product(1-x_b/x_a); B_i = W times the i-th operator multiplier.
    W = Counter()
    B = [defaultdict(Counter) for _ in range(4)]
    for bits in product((0, 1), repeat=6):
        factors = list(zip(pairs, bits))
        u = tuple(sum(bit for (a, b), bit in factors if a <= j < b)
                  for j in range(3))
        if any(s > bound for s, bound in zip(u, box)):
            continue
        sign = (-1) ** sum(bits)
        W[u] += sign
        for i in range(4):
            tdeg = sum((i == a and bit == 0) or (i == b and bit == 1)
                       for (a, b), bit in factors)
            B[i][u][k * tdeg] += sign
    assert W[zero] == 1
    assert all(B[i][zero] == {k * (3-i): 1} for i in range(4))
    return W, B

def add_shift(out, poly, shift, scale):
    if not scale:
        return
    size = len(poly) + shift
    if len(out) < size:
        out.extend([0] * (size - len(out)))
    for j, v in enumerate(poly, shift):
        out[j] += scale * v

def exact_quotient(a, den):
    den = {j: v for j, v in den.items() if v}
    top = max(den)
    assert abs(den[top]) == 1
    while a and not a[-1]:
        a.pop()
    result = [0] * max(0, len(a) - top)
    for i in reversed(range(len(result))):
        v = a[i + top] * den[top]
        result[i] = v
        if v:
            for j, c in den.items():
                a[i+j] -= c * v
    assert not any(a), "nonzero remainder in eigenvalue recurrence"
    return result or [0]

def compute(p, k):
    mu = (3*p, 2*p, p, 0)
    W, B = operator(k)
    G = [1]
    for i, width in enumerate(mu):
        for j in range(1, width + 1):
            leg = sum(w >= j for w in mu[i+1:])
            r = width - j + k * (leg + 1)
            G = [sum(G[max(0, d-r+1):d+1]) for d in range(len(G)+r-1)]
    D = len(G) - 1
    nu = {(a,b,c): (3*p-a, 2*p+a-b, p+b-c, c) for a,b,c in states}
    seed = tuple(mu[i] + k*(3-i) for i in range(4))
    h = {zero: G}  # h[d] = G_mu [z^d] H
    for d in states[1:]:
        den = Counter(seed)
        den.subtract(nu[d][i] + k*(3-i) for i in range(4))
        rhs = []
        for e, poly in h.items():
            u = tuple(x-y for x, y in zip(d, e))
            if min(u) < 0:
                continue
            multiplier = Counter()
            for i, exponent in enumerate(nu[e]):
                for shift, c in B[i].get(u, {}).items():
                    multiplier[exponent + shift] += c
            for exponent in seed:
                multiplier[exponent] -= W[u]
            for shift, c in multiplier.items():
                add_shift(rhs, poly, shift, c)
        h[d] = exact_quotient(rhs, den)
        assert len(h[d]) <= D + 1

    F = [0] * (D + 1)
    for e, poly in h.items():
        u = tuple(x-y for x, y in zip(box, e))
        add_shift(F, poly, 0, W[u])
    assert F == F[::-1], "reciprocity failed"
    support = [i for i, v in enumerate(F) if v]
    neg = [(i, v) for i, v in enumerate(F) if v < 0]
    lo, hi = (support[0], support[-1]) if support else (None, None)
    print("p,k =", (p,k), "D =", D, "support endpoints =", (lo,hi),
          "nonzero =", len(support), "negative count =", len(neg),
          "first negative =", neg[:1],
          "first four on support =", [(i,F[i]) for i in support[:4]],
          "floor-center coefficient =", F[D//2], "F(1) =", sum(F),
          flush=True)

for p in (6, 7, 8):
    for k in (2, 3, 4):
        compute(p, k)
```
