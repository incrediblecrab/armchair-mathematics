```python
from fractions import Fraction as F
from itertools import combinations, accumulate
from math import comb, factorial, lcm

def interpolate(values):
    # Newton forward differences, converted to ascending monomial coefficients.
    v = list(values)
    d = len(v) - 1
    scale = factorial(d)
    out = [0] * (d + 1)
    falling = [1]
    for j in range(d + 1):
        a = v[0] * (scale // factorial(j))
        for i, b in enumerate(falling):
            out[i] += a * b
        falling = [x - j*y for x, y in zip([0] + falling, falling + [0])]
        v = [y-x for x, y in zip(v, v[1:])]
    return [F(x, scale) for x in out]

def evaluate(coeffs, x):
    s = 0
    for a in reversed(coeffs):
        s = s*x + a
    return s

B = [F(1)]
def bernoulli_plus(j):
    while len(B) <= j:
        m = len(B)
        B.append(1 - sum(comb(m+1, k)*B[k] for k in range(m))/(m+1))
    return B[j]
assert bernoulli_plus(1) == F(1, 2) and bernoulli_plus(4) == -F(1, 30)

def run(r, n):
    lam = tuple(range(n, n-r, -1))
    top = lam[:-1] + (lam[-1]-1,)
    mus = [tuple(n-2*i+e for i in range(1, r-2)) + (0,)*3 for e in (-1, 0, 1)]
    states = []
    for h in range(r-3, r+1):
        for parts in combinations(range(n, 0, -1), h):
            a = parts + (0,)*(r-h)
            if all(lo <= x <= hi for lo, x, hi in zip(mus[0], a, top)):
                states.append(a)
    states.sort(key=sum, reverse=True)
    index = {a: s for s, a in enumerate(states)}
    assert states[0] == top

    # A cover removes the rightmost cell in one row, leaving a strict diagram.
    by_cell = {}
    children = [[] for _ in states]
    for s, a in enumerate(states):
        for i, x in enumerate(a):
            if x <= mus[0][i]:
                continue
            h = index.get(a[:i] + (x-1,) + a[i+1:])
            if h is not None:
                by_cell.setdefault((i, i+x), []).append((s, h))
                children[s].append((i, h))
    sweep = [by_cell[c] for c in sorted(by_cell, reverse=True)]
    ds = [sum(lam)-sum(mu) for mu in mus]
    D = max(ds)

    # In a reverse row-major sweep, each difference beta/alpha can be
    # removed in exactly one order. One sweep therefore applies Z.
    v = [0]*len(states)
    v[0] = 1
    samples = [[] for _ in mus]
    for k in range(D+2):
        for mu, seq in zip(mus, samples):
            seq.append(v[index[mu]])
        if k <= D:
            for edges in sweep:
                for s, h in edges:
                    v[h] += v[s]

    # Independent linear-extension count by single-cell removals.
    # Row-major labels descend precisely when the next forward row is smaller.
    bits = factorial(D).bit_length() + 1
    mask = (1 << bits) - 1
    paths = [[0]*r for _ in states]
    for i, h in children[0]:
        paths[h][i] = 1
    for s in range(1, len(states)):
        p = paths[s]
        for i, h in children[s]:
            paths[h][i] += (sum(p[:i]) << bits) + sum(p[i:])

    rows = []
    for e, mu, d, seq in zip((-1, 0, 1), mus, ds, samples):
        R = interpolate(seq[:d])
        omega_values = list(accumulate(seq))
        omega = interpolate(omega_values[:d+1])
        assert R[-1] > 0 and omega[0] == 0 and omega[-1] > 0
        assert evaluate(R, d) == seq[d] and evaluate(R, d+1) == seq[d+1]
        assert evaluate(omega, d+1) == omega_values[d+1]

        terms = [a*bernoulli_plus(j) for j, a in enumerate(R)]
        pos = sum(t for t in terms if t > 0)
        neg = -sum(t for t in terms if t < 0)
        packed = sum(paths[index[mu]])
        desc = []
        while packed:
            desc.append(packed & mask)
            packed >>= bits
        # The deleted maximum receives the largest label; appending it adds no descent.
        linear_ext = sum(F((-1)**j * a, d*comb(d-1, j)) for j, a in enumerate(desc))
        assert pos-neg == omega[1] == linear_ext
        assert sum(desc) == omega[-1]*factorial(d)
        bad = [(j, c) for j, c in enumerate(omega) if c < 0]
        zeros = sum(c == 0 for c in omega[1:])
        print((r, n, e), "d", d, "R(2)", seq[2], "linear", omega[1],
              "negative", len(bad), "nonconstant zeros", zeros,
              "negative/positive ppm floor", (10**6*neg)//pos, flush=True)
        if bad:
            print("COUNTEREXAMPLE", lam, tuple(x for x in mu if x), "R(0)..R(d-1)", seq[:d],
                  "negative coefficients", [(j, str(c)) for j, c in bad], flush=True)
        rows.append(((r,n,e), pos, neg, omega[1], d, zeros, len(bad), desc))
    return rows

rows = [z for r in (6,7,8) for n in (2*r-3, 2*r-1) for z in run(r,n)]
for title, row in (("smallest linear", min(rows, key=lambda a: a[3])),
                   ("strongest cancellation", max(rows, key=lambda a: a[2]/a[1]))):
    key, p, q, net, d, zeros, bad, desc = row
    den = lcm(p.denominator, q.denominator)
    print(title, key, "positive numerator", int(p*den), "negative magnitude numerator",
          int(q*den), "common denominator", den, "net", net)
print("total nonconstant coefficients", sum(a[4] for a in rows),
      "zeros", sum(a[5] for a in rows), "negatives", sum(a[6] for a in rows))
```
