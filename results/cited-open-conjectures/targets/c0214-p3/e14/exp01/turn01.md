```python
from fractions import Fraction
from itertools import product
from math import comb, factorial, lcm

def proper_chains(mu, lam):
    r = len(lam)
    n = sum(lam) - sum(mu)
    ideals = []

    def visit(prefix, cap):
        i = len(prefix)
        if i == r:
            ideals.append(prefix)
            return
        for x in range(mu[i], min(cap, lam[i]) + 1):
            visit(prefix + (x,), max(0, x - 1))

    visit((), lam[0])
    assert ideals[0] == mu and ideals[-1] == lam
    index = {nu: k for k, nu in enumerate(ideals)}
    edges = [[] for _ in lam]
    for k, nu in enumerate(ideals):
        for i, x in enumerate(nu):
            if x > mu[i] and (i == r - 1 or x - 1 > nu[i+1] or nu[i+1] == 0):
                src = index[nu[:i] + (x - 1,) + nu[i+1:]]
                assert src < k
                edges[i].append((src, k))

    f = [1] + [0] * (len(ideals) - 1)
    C = [0]
    for j in range(1, n + 1):
        g = f.copy()
        # Each comparable pair has one path adding its cells row by row.
        for row in edges:
            for src, dst in row:
                g[dst] += g[src]
        f = [v - u for u, v in zip(f, g)]
        C.append(f[-1])
    assert C[1] == 1 and C[2] == len(ideals) - 2
    return C

def descent_counts(cells, induced=False):
    cells = sorted(cells)
    n = len(cells)
    pred = []
    for k, (i, j) in enumerate(cells):
        pred.append(sum(1 << h for h, (u, v) in enumerate(cells[:k])
                        if u <= i and v <= j and (induced or u == i or v == j)))
    full = (1 << n) - 1
    width = factorial(n).bit_length()  # Each packed coefficient is at most n!.
    layer = {0: {-1: 1}}
    for _ in cells:
        nxt = {}
        for mask, endings in layer.items():
            left = full ^ mask
            while left:
                bit = left & -left
                left ^= bit
                k = bit.bit_length() - 1
                if pred[k] & ~mask:
                    continue
                packed = sum(v << (width if h > k else 0) for h, v in endings.items())
                nxt.setdefault(mask | bit, {})[k] = packed
        layer = nxt
    packed = sum(layer[full].values())
    digit = (1 << width) - 1
    return [(packed >> (width*d)) & digit for d in range(n)]

def descent_slope(E):
    n = len(E)
    return sum(Fraction((-1)**d * e, n * comb(n-1, d)) for d, e in enumerate(E))

def factorial_scaled_coefficients(C):
    n = len(C) - 1
    fall, out = [1], [0] * (n + 1)
    for j in range(1, n + 1):
        fall = [x - (j-1)*y for x, y in zip([0] + fall, fall + [0])]
        scale = C[j] * (factorial(n) // factorial(j))
        for k, x in enumerate(fall):
            out[k] += scale * x
    return out

rows = {}
positive_coeffs = zero_coeffs = negative_coeffs = 0
for a, b, gap, p in product((4, 5), (9, 11), (3, 5), (2, 4)):
    r = b + 2
    c = r + gap
    lam = tuple(c-i+1 for i in range(1, r+1))
    mu = tuple(c-i if i < a else c-p-i if i < b else 0 for i in range(1, r+1))
    cells = {(i, j) for i in range(1, r+1) for j in range(i+mu[i-1], i+lam[i-1])}
    seed = {(1,c), (2,c), (3,c), (a,c-p), (b,b), (b,c-p), (r,c)}
    assert seed <= cells and descent_slope(descent_counts(seed, induced=True)) == Fraction(-1,420)

    C = proper_chains(mu, lam)
    n = len(cells)
    assert n == len(C)-1
    D = lcm(*range(1, n+1))
    S = sum((-1)**(j-1) * (D//j) * C[j] for j in range(1, n+1))
    slope = Fraction(S, D)
    E = descent_counts(cells)
    assert slope == descent_slope(E)
    assert all(C[j] == sum(e * comb(n-1-d, n-j) for d, e in enumerate(E))
               for j in range(1, n+1))
    coeff = factorial_scaled_coefficients(C)
    assert coeff[0] == 0 and Fraction(coeff[1], factorial(n)) == slope
    positive_coeffs += sum(x > 0 for x in coeff[1:])
    zero_coeffs += sum(x == 0 for x in coeff[1:])
    negative_coeffs += sum(x < 0 for x in coeff[1:])
    key = a, b, gap, p
    if any(x < 0 for x in coeff):
        print("COUNTEREXAMPLE", key, "lambda", lam, "mu", tuple(filter(None, mu)),
              "negative coefficients", [(k, str(Fraction(x, factorial(n))))
                                        for k, x in enumerate(coeff) if x < 0],
              "C[1:]", C[1:], flush=True)
    rows[key] = (slope, n, S, D, C[2]+2, C[-1], 3*C[1]+3*C[2]+C[3])
    if p == 4:
        s2 = rows[a,b,gap,2][0]
        print("(a,b,c-r)", key[:3], "s2", s2, "s4", slope, "s4-s2", slope-s2, flush=True)

minimum = min(v[0] for v in rows.values())
print("minimum: (a,b,c-r,p); (slope,n,S,D,Omega(2),C_n,Omega(3))")
for key, data in rows.items():
    if data[0] == minimum:
        print(key, *(str(x) for x in data))
print("nonconstant coefficient signs (+,0,-):", positive_coeffs, zero_coeffs, negative_coeffs)
```
