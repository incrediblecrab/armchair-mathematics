```python
from functools import cache
from itertools import accumulate, product
from math import factorial, prod

targets = [(m + 6, m + 4, m + 2, m) for m in (1, 2, 3)]

@cache
def strips(rho):
    edges = []
    for padded in product(*(range(b, a + 1) for a, b in zip(rho, rho[1:] + (0,)))):
        nu = tuple(x for x in padded if x)
        if nu == rho:
            continue
        removed = {j for a, b in zip(rho, padded) for j in range(b + 1, a + 1)}
        assert len(removed) == sum(rho) - sum(nu)
        ends = sorted(j for j in removed if j + 1 not in removed)
        edges.append((nu, tuple(rho.count(j) for j in ends)))
    return edges

# Polynomials are lists of Python integers in ascending degree.
def box(p, h):  # multiply by [h]_t
    if not p or h == 1:
        return p
    differences = (x - y for x, y in zip(p + [0]*h, [0]*h + p))
    return list(accumulate(differences))[:-1]

def one_minus(p, h):
    a = p + [0]*h
    a[h:] = [x - y for x, y in zip(a[h:], p)]
    return a

def add_shift(a, p, shift=0):
    if p:
        end = shift + len(p)
        if end > len(a):
            a.extend([0] * (end - len(a)))
        a[shift:end] = [x + y for x, y in zip(a[shift:end], p)]

def run(k):
    polynomials = {(): [1]}
    def S(rho):
        if rho in polynomials:
            return polynomials[rho]
        n = sum(rho)
        groups = [[] for _ in range(n)]
        for nu, mults in strips(rho):
            p = box(S(nu), mults[0])  # cancel exactly one (1-t) from phi
            for h in mults[1:]:
                p = one_minus(p, h)
            add_shift(groups[sum(nu)], p)

        a = []
        for s, group in enumerate(groups):
            if s:
                a = box(a, k*s)
            add_shift(a, group, k*s)
        while a and a[-1] == 0:
            a.pop()
        assert a

        # Independent t=1 check: P_rho(1)=m_rho. The one-row Cauchy
        # product at t=1 gives n! times prod_i prod_j(1+kj)/rho_i!.
        assert sum(a) * prod(factorial(r) for r in rho) == (
            factorial(n) * prod(1 + k*j for r in rho for j in range(r))
        )
        polynomials[rho] = a
        return a

    for rho in targets:
        p = S(rho)
        lo = next(i for i, x in enumerate(p) if x)
        print("target", rho, "k", k, "support endpoints", (lo, len(p)-1),
              "endpoint coefficients", (p[lo], p[-1]), "min on interval", min(p[lo:]),
              "negative count", sum(x < 0 for x in p), "S(1)", sum(p))
    bad = [(sum(r), r, d, x) for r, p in polynomials.items()
           for d, x in enumerate(p) if x < 0]
    print("k", k, "nonempty targets visited", len(polynomials)-1,
          "negative coefficients over all targets", len(bad))
    if bad:
        n, rho, d, x = min(bad)
        print("WITNESS: source", (n,), "target", rho, "k", k, "degree", d,
              "coefficient", x, "nearby", list(enumerate(
                  polynomials[rho][max(0,d-3):d+4], max(0,d-3)))))

for k in (2, 3, 4):
    run(k)
```
