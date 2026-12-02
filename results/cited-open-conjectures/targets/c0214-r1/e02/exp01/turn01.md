```python
from fractions import Fraction
from math import comb, factorial
from sympy import Matrix

def strict_chains(h, w):
    lam = tuple(h + w - i for i in range(1, h + 1))
    mu = tuple(range(h - 1, 1, -1)) + (0, 0)
    cells = [(i, j) for i, (a, b) in enumerate(zip(lam, mu), 1)
             for j in range(i + b, i + a)]
    m = len(cells)
    index = {p: r for r, p in enumerate(cells)}
    assert m == h * w + 1
    assert set(cells) == ({(i, j) for i in range(1, h + 1)
                           for j in range(h, h + w)} | {(h - 1, h - 1)})

    ideals = [0]
    for r, (i, j) in enumerate(cells):
        pred = sum(1 << index[p] for p in ((i - 1, j), (i, j - 1)) if p in index)
        ideals += [a | (1 << r) for a in ideals if a & pred == pred]
    n = len(ideals)
    assert n == comb(h + w, h) + comb(h + w - 2, h - 2)
    ids = {a: q for q, a in enumerate(ideals)}
    edges = []
    for r in range(m):
        bit = 1 << r
        edges.append([(ids[a ^ bit], q) for q, a in enumerate(ideals)
                      if a & bit and (a ^ bit) in ids])

    top = ids[(1 << m) - 1]
    c = [0] * n
    c[ids[0]] = 1
    counts = [0]
    for k in range(1, m + 1):
        z = c.copy()
        # Each I <= J contributes once: add the cells of J\I in row-major order.
        for group in edges:
            for src, dst in group:
                z[dst] += z[src]
        c = [a - b for a, b in zip(z, c)]
        counts.append(c[top])
    assert counts[1:3] == [1, n - 2] and all(x > 0 for x in counts[1:])
    return n, counts

def scaled_coefficients(c):
    # Integer monomial coefficients of m! * sum_k c[k] * binom(t,k).
    m = len(c) - 1
    scale = factorial(m)
    p = [c[m]]
    for k in reversed(range(m)):
        q = [-k * v for v in p] + [0]
        for j, v in enumerate(p, 1):
            q[j] += v
        q[0] += c[k] * (scale // factorial(k))
        p = q
    assert p[0] == 0 and sum(p) == scale
    return p, scale

def flagged(h, w, t, u):
    def entry(i, j):
        k = w - i + j
        b = (u if i < 2 else t) + i
        return comb(b + k - 1, k) if k >= 0 else 0
    return int(Matrix([[entry(i, j) for j in range(h)] for i in range(h)]).det())

rows = []
first_negative = None
positive = zero = negative = 0
for s in range(11, 15):
    for h in range(3, s - 2):
        w = s - h
        n, c = strict_chains(h, w)
        p, scale = scaled_coefficients(c)
        L = sum(Fraction((-1)**(k - 1) * c[k], k) for k in range(1, len(c)))
        assert L == Fraction(p[1], scale)
        t = 3
        flags = [flagged(h, w, t, u) for u in range(1, t + 1)]
        box = Fraction(1)
        for i in range(1, h + 1):
            for j in range(1, w + 1):
                box *= Fraction(t + i + j - 2, i + j - 1)
        assert flags[-1] == box
        assert sum(flags) == sum(comb(t, k) * c[k] for k in range(t + 1))
        assert scale * sum(flags) == sum(v * t**j for j, v in enumerate(p))
        box_linear = Fraction(factorial(h - 1) * factorial(w - 1), factorial(s - 1))
        ratio = L / box_linear
        rows.append((ratio, h, w, L, box_linear))
        print(f"h={h} w={w} ideals={n} L={L} ratio={ratio}")
        positive += sum(v > 0 for v in p[1:])
        zero += sum(v == 0 for v in p[1:])
        negative += sum(v < 0 for v in p[1:])
        for j, v in enumerate(p):
            if v < 0 and first_negative is None:
                first_negative = (h, w, j, Fraction(v, scale), c[1:])

assert len(rows) == 30
print("minimum ratio (ratio,h,w,L,box_linear):", min(rows))
print("minimum raw L:", min((L, h, w) for _, h, w, L, _ in rows))
print("positive-degree coefficients (+,0,-):", positive, zero, negative)
if first_negative is not None:
    print("certificate (h,w,degree,coefficient,c_1 through c_m):", first_negative)
```
