```python
from itertools import product
from math import comb, prod
import sympy as sp

y = sp.Symbol("y")
p = [0 if m == 0 else 2 if m.bit_count() == 1
     else 3 if m.bit_count() == 2 and m != 0b1100 else 4
     for m in range(16)]
outside = [tuple(i for i in range(4) if not (m >> i) & 1) for m in range(16)]
assert all(p[a] <= p[a | b] and p[a] + p[b] >= p[a & b] + p[a | b]
           for a, b in product(range(16), repeat=2))

def compute(k, s, t):
    n = (2*k+s, 2*k, 2*k+t, 2*k)
    r = 4*k
    R = {v: min(k*p[m] + sum(v[i] for i in outside[m]) for m in range(16))
         for v in product(*(range(ni+1) for ni in n))}
    assert all(R[tuple(ni if (m >> i) & 1 else 0 for i, ni in enumerate(n))] == k*p[m]
               for m in range(16))

    # Initialize the right-hand side B[v,top] of K H* = B.
    h = {}
    for v, rv in R.items():
        if all(R[v[:i] + (vi+1,) + v[i+1:]] == rv+1
               for i, vi in enumerate(v) if vi < n[i]):
            c = r-rv
            h[v] = [0]*c + [(-1)**c]

    for w in sorted(h, key=R.__getitem__, reverse=True):
        rw = R[w]
        hw = h[w]
        if w != n:
            assert hw.pop() == 0 and hw == hw[::-1]
        # Precompute -K[v,w] h[w] for each possible rank gap.
        update = {}
        for d in range(1, rw+1):
            u = [0]*(len(hw)+d)
            for i, a in enumerate(hw):
                for j in range(i, i+d+1):
                    u[j] -= (-1)**d * a
            update[d] = u
        choices = [[comb(ni-a, wi-a) for a in range(wi+1)] for ni, wi in zip(n, w)]
        for v in product(*(range(wi+1) for wi in w)):
            if v == w or v not in h:
                continue
            multiplicity = prod(row[a] for row, a in zip(choices, v))
            hv = h[v]
            for j, a in enumerate(update[rw-R[v]]):
                hv[j] += multiplicity*a

    H = h[(0, 0, 0, 0)]
    # Independent constant-term check: signed count of spanning subsets.
    mu = sum((-1)**sum(v) * prod(comb(ni, vi) for ni, vi in zip(n, v))
             for v, rv in R.items() if rv == r)
    assert H[0] == (-1)**r * mu

    residual = H.copy()
    gamma = []
    for i in range((r-1)//2+1):
        a = residual[i]
        gamma.append(a)
        for j in range(r-2*i):
            residual[i+j] -= a*comb(r-1-2*i, j)
    assert not any(residual) and min(gamma) >= 0 and gamma[0] > 0
    P = sp.Poly.from_list(gamma[::-1], y, domain=sp.QQ)
    Q = P.exquo(P.gcd(P.diff()))
    sturm = Q.sturm()

    def variations(values):
        signs = [sp.sign(a) for a in values if a != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    left = variations([(-1)**f.degree() * f.LC() for f in sturm])
    right = variations([f.eval(0) for f in sturm])
    print((k, s, t), "flat_types", len(h), "gamma_ascending", gamma,
          "degQ,V(-inf),V(0)", (Q.degree(), left, right),
          "FAIL" if left-right < Q.degree() else "PASS", flush=True)
    return P

for k in (2, 3):
    polys = [compute(k, s, t) for s, t in product((0, k, 2*k), repeat=2)]
    # Look for common rational separating points across all nine enlargements.
    runs = []
    for z in [-sp.Integer(2)**e for e in range(20, -25, -1)] + [sp.Integer(0)]:
        signs = {sp.sign(f.eval(z)) for f in polys}
        if len(signs) != 1 or 0 in signs:
            continue
        sign, = signs
        if not runs or runs[-1][0] != sign:
            runs.append((sign, []))
        runs[-1][1].append(z)
    print("k", k, "common (point, Gamma sign) in increasing order:",
          [(min(points, key=lambda q: abs(q.p)+q.q), sign) for sign, points in runs],
          flush=True)
```
