```python
from fractions import Fraction
from math import factorial
from itertools import product
import numpy as np

def diagram(part):
    return {(i, j) for i, length in enumerate(part, 1)
            for j in range(i, i + length)}

def ideal_lattice(cells):
    cells = sorted(cells)
    bit = {x: 1 << k for k, x in enumerate(cells)}
    ideals = [0]
    for i, j in cells:
        pred = bit.get((i - 1, j), 0) | bit.get((i, j - 1), 0)
        ideals += [s | bit[i, j] for s in ideals if s & pred == pred]
    index = {s: k for k, s in enumerate(ideals)}
    edges = []
    for x in cells:
        b = bit[x]
        src = [k for k, s in enumerate(ideals) if not s & b and s | b in index]
        dst = [index[ideals[k] | b] for k in src]
        edges.append((np.array(src, dtype=np.intp), np.array(dst, dtype=np.intp)))
    assert ideals[0] == 0 and ideals[-1] == (1 << len(cells)) - 1
    return bit, ideals, edges

def sweep(a, edges):
    # Each ideal extension has a unique row-major sequence of newly added cells.
    for src, dst in edges:
        a[dst] += a[src]

def initial(shape):
    a = np.zeros(shape, dtype=object)
    a.flat[0] = 1
    return a

def endpoint_counts(ideals, edges, steps, strict_steps=False):
    a = initial((len(ideals),))
    counts = [0]
    for _ in range(steps):
        if strict_steps:
            old = a.copy()
        sweep(a, edges)
        if strict_steps:
            a -= old
        counts.append(int(a[-1]))
    return counts

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return out

def linear(c):
    return sum(Fraction((-1)**(k-1) * c[k], k) for k in range(1, len(c)))

def scaled_coefficients(c):
    # Return the ordinary coefficients multiplied by m!, using the Newton basis.
    m = len(c) - 1
    scale = factorial(m)
    p, falling = [0] * (m + 1), [1]
    for k, ck in enumerate(c):
        weight = ck * (scale // factorial(k))
        for j, v in enumerate(falling):
            p[j] += weight * v
        falling = [u - k*v for u, v in zip([0] + falling, falling + [0])]
    return p

betas = [(7, 5, 3, 1), (8, 7, 4, 2), (8, 6, 5, 3, 1)]
results = []
positive = zero = negative = 0
print("beta r w | [t]F1 [t]F2 [t]F12 | [t]Omega", flush=True)

for beta, r, w in product(betas, (2, 3), (3, 5, 7)):
    C = r + beta[0] - 1
    lam = tuple(C + w - i for i in range(1, r + 1)) + beta
    mu = tuple(C - i for i in range(1, r + 1))
    cells = diagram(lam) - diagram(mu)
    upper = {x for x in cells if x[0] <= r}
    lower = cells - upper
    seam = sorted(j for i, j in upper if i == r and (r + 1, j) in lower)
    assert seam == [C, C + 1]
    m = len(cells)
    steps = m + 1
    ub, U, ue = ideal_lattice(upper)
    lb, B, be = ideal_lattice(lower)

    forbidden = []
    for j in seam:
        u_present = np.array([bool(s & ub[r, j]) for s in U])
        b_absent = np.array([not (s & lb[r + 1, j]) for s in B])
        forbidden.append(u_present[:, None] & b_absent[None, :])

    violations = []
    for bad in (forbidden[0], forbidden[1], forbidden[0] | forbidden[1]):
        a = initial((len(U), len(B)))
        values = [0]
        for _ in range(steps):
            sweep(a, ue)
            a[bad] = 0  # Lower partner must already have a strictly earlier label.
            sweep(a.T, be)
            values.append(int(a[-1, -1]))
        violations.append(values)

    uv = endpoint_counts(U, ue, steps)
    bv = endpoint_counts(B, be, steps)
    free = [x*y for x, y in zip(uv, bv)]
    omega = [p - x - y + z for p, x, y, z in zip(free, *violations)]
    fc = [differences(v) for v in violations]
    assert all(c[-1] == 0 for c in fc) and linear(differences(free)) == 0
    f1, f2, f12 = (linear(c) for c in fc)
    L = f12 - f1 - f2

    # Independent strict-chain count on the actual shifted diagram, with no reversals.
    _, I, edges = ideal_lattice(cells)
    chain = endpoint_counts(I, edges, steps, strict_steps=True)
    assert omega[1] == 1 and omega[2] == len(I)
    assert chain == differences(omega) and chain[-1] == 0
    chain = chain[:-1]
    p = scaled_coefficients(chain)
    assert p[0] == 0 and Fraction(p[1], factorial(m)) == L
    positive += sum(v > 0 for v in p[1:])
    zero += sum(v == 0 for v in p[1:])
    negative += sum(v < 0 for v in p[1:])
    print(beta, r, w, "|", f1, f2, f12, "|", L, flush=True)
    results.append((L, beta, r, w, lam, mu, f1, f2, f12))
    if any(v < 0 for v in p):
        print("COUNTEREXAMPLE lambda,mu =", lam, mu,
              "negative (degree,coefficient) =",
              [(j, str(Fraction(v, factorial(m)))) for j, v in enumerate(p) if v < 0],
              "strict-chain certificate c_0,...,c_m =", chain, flush=True)

print("Positive-degree coefficient signs (+,0,-):", positive, zero, negative)
print("Crossings:", sum(x[0] < 0 for x in results), "of", len(results))
print("Minimum (L,beta,r,w,lambda,mu,F1lin,F2lin,F12lin):", min(results))
```
