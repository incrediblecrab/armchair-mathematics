```python
from fractions import Fraction as F
from itertools import product
from math import factorial, lcm
import numpy as np

d = 37
qs = (2, 4, 8)
scale, weight = {}, {}
for q in qs:
    w = [F(1)]
    for j in range(1, d + 1):
        w.append(w[-1] * F(1 - q * (j - 1), q * j))
    scale[q] = lcm(*(v.denominator for v in w))
    weight[q] = [v.numerator * (scale[q] // v.denominator) for v in w]

def interval(lo, hi):
    def generate(p):
        i = len(p)
        if i == len(hi):
            yield p
            return
        cap = min(hi[i], max(0, p[-1] - 1)) if p else hi[i]
        for k in range(lo[i], cap + 1):
            yield from generate(p + (k,))

    states = list(generate(()))
    index = {p: i for i, p in enumerate(states)}
    assert states[0] == lo and states[-1] == hi
    arcs = {}
    for dst, p in enumerate(states):
        for i, k in enumerate(p):
            if k > lo[i]:
                pred = p[:i] + (k - 1,) + p[i+1:]
                if pred in index:
                    arcs.setdefault((i, k), []).append((index[pred], dst))
    # Every inclusion has exactly one path adding its cells in row-major order.
    sweep = [np.array(arcs[c], dtype=np.intp).T for c in sorted(arcs)]
    return index, sweep

def chain_pass(n, sweep, start, end):
    c = np.zeros(n, dtype=object)
    c[start] = 1
    values = {q: c * weight[q][0] for q in qs}
    endpoint = [int(c[end])]
    for j in range(1, d + 1):
        z = c.copy()
        for src, dst in sweep:
            z[dst] += z[src]
        c = z - c  # Remove equality: this transition must be a proper inclusion.
        endpoint.append(int(c[end]))
        for q in qs:
            values[q] += c * weight[q][j]
    return values, endpoint

def monomial_numerators(c):
    # Common denominator d!; this also checks for witnesses at untested dyadics.
    coeff = [0] * (d + 1)
    falling = [1]
    for j, count in enumerate(c):
        m = count * (factorial(d) // factorial(j))
        for k, v in enumerate(falling):
            coeff[k] += m * v
        falling = [u - j*v for u, v in zip([0] + falling, falling + [0])]
    return coeff

rows = {q: [] for q in qs}
eta = (13, 11, 8, 6, 4, 2)
for a, b in product(range(3), repeat=2):
    hi = (16, 14, 11+a, 10-a, 7, 5, 3, 1)
    lo = (11, 9, 6+b, 4-b, 0, 0, 0, 0)
    assert sum(hi) - sum(lo) == d
    index, sweep = interval(lo, hi)
    n = len(index)
    marked = [index[tuple(h+e for h, e in zip(eta, eps)) + (0, 0)]
              for eps in product((0, 1), repeat=6)]
    assert len(set(marked)) == 64 and min(marked) > 0 and max(marked) < n-1

    left, c = chain_pass(n, sweep, 0, n-1)
    right, cr = chain_pass(n, [(v, u) for u, v in reversed(sweep)], n-1, 0)
    assert c == cr and c[:3] == [0, 1, n-2] and c[-1] > 0
    coeff = monomial_numerators(c)
    assert coeff[0] == 0 and sum(coeff) == factorial(d)
    print("a,b =", a, b, "strict intermediates =", n-2,
          "positive nonconstant coefficients =", sum(v > 0 for v in coeff[1:]),
          flush=True)

    budget = F(1)
    for q in qs:
        D = scale[q]
        u, v = left[q], right[q]
        omega = F(int(u[-1]), D)
        subtotal = F(int((u[marked] * v[marked]).sum()), D*D)
        middle = F(int((u[1:-1] * v[1:-1]).sum()), D*D)
        assert middle + 2*omega == budget
        assert omega == sum(F(k, factorial(d) * q**i) for i, k in enumerate(coeff))
        rows[q].append((a, b, omega, subtotal, middle, budget))
        if middle > budget:
            print("WITNESS:", hi, lo, F(1,q), omega, "C_0,...,C_37 =", c)
        budget = omega
    if min(coeff) < 0:
        print("Negative monomial coefficients:",
              [(i, F(v, factorial(d))) for i, v in enumerate(coeff) if v < 0],
              "C_0,...,C_37 =", c)

for q, rs in rows.items():
    D = lcm(*(v.denominator for r in rs for v in r[2:5]))
    print(f"\nx=1/{q}, common denominator={D}")
    print("a b | numerators: Omega(x), subtotal64, full middle")
    for a, b, omega, subtotal, middle, budget in rs:
        print(a, b, *(int(v*D) for v in (omega, subtotal, middle)))
    closest = max(rs, key=lambda r: r[4]/r[5])
    print("Largest full middle / budget:", closest[:2], closest[4]/closest[5])
    print("Smallest Omega:", min((r[2], r[:2]) for r in rs))
    print("Range of subtotal64 / budget:",
          min(r[3]/r[5] for r in rs), max(r[3]/r[5] for r in rs))
```
