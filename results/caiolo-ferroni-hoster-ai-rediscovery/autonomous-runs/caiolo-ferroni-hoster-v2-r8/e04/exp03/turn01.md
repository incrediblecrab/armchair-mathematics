```python
from collections import Counter
from fractions import Fraction
from math import comb
from sympy import Poly, ZZ, symbols

z = symbols("z")
ranks = (7, 10, 13, 16, 20)
orders = (2, 3, 8, 31)
N = max(ranks)

def partition_table(min_size):
    # Choose the block containing the least remaining label.
    T = [[0] * (N + 1) for _ in range(N + 1)]
    T[0][0] = 1
    for a in range(1, N + 1):
        for b in range(1, a // min_size + 1):
            T[a][b] = sum(comb(a - 1, s - 1) * T[a - s][b - 1]
                          for s in range(min_size, a + 1))
    return T

S, A = partition_table(1), partition_table(2)

def flat_types(n, m, k):
    out = Counter()
    # Empty zero block: choose exactly the unmarked and marked singletons.
    for u in range(n - k + 1):
        for v in range(k + 1):
            a = n - u - v
            choices = comb(n - k, u) * comb(k, v)
            for b in range(a // 2 + 1):
                if A[a][b]:
                    p = u + v + b
                    out[p, p - u] += choices * A[a][b] * m**(a - b)
    # Nonempty zero block: every remaining block is marked in the contraction.
    for s in range(1, n + 1):
        choices = k if s == 1 else comb(n, s)
        a = n - s
        for p in range(a + 1):
            if choices and S[a][p]:
                out[p, p] += choices * S[a][p] * m**(a - p)
    return out

def characteristic(n, m, k):
    f = [1]
    for root in [1 + i*m for i in range(n - 1)] + [(n - 1)*(m - 1) + k]:
        g = [0] * (len(f) + 1)
        for i, a in enumerate(f):
            g[i] -= root*a
            g[i + 1] += a
        f = g
    return f

def gamma(h):
    D = len(h) - 1
    residual = list(h)
    g = []
    for j in range(D // 2 + 1):
        a = residual[j]
        g.append(a)
        for i in range(D - 2*j + 1):
            residual[i + j] -= a * comb(D - 2*j, i)
    assert not any(residual) and g[0] > 0 and min(g) >= 0
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def sign(a):
    a = int(a)
    return (a > 0) - (a < 0)

def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    f = Poly.from_list(list(reversed(g)), z, domain=ZZ)
    sf = f.sqf_part().to_field()
    seq = [sf]
    if sf.degree():
        seq.append(sf.diff())
        while seq[-1].degree() > 0:
            rem = -seq[-2].rem(seq[-1])
            assert not rem.is_zero
            # Divide only by positive scalars to retain the Sturm signs.
            seq.append(rem.clear_denoms(convert=True)[1].primitive()[1].to_field())
    left = variations(sign(q.LC()) * (-1)**int(q.degree()) for q in seq)
    right = variations(sign(q.TC()) for q in seq)
    return int(f.degree()), int(sf.degree()), left, right

rows = {n: {} for n in ranks}
stats = {n: Counter() for n in ranks}
failures = []
for m in orders:
    H, chi = {(0, 0): [1]}, {(0, 0): [1]}
    for n in range(1, N + 1):
        for k in (range(1, 2) if n == 1 else range(n + 1)):
            types = flat_types(n, m, k)
            assert types[n, k] == types[0, 0] == 1
            if n >= 2:
                assert sum(w for (p, c), w in types.items() if p == n-1) == m*comb(n, 2) + k
            chi[n, k] = characteristic(n, m, k)
            # Independent check: zeta * chi = zeta^rev on the full interval.
            check = [0] * (n + 1)
            for t, w in types.items():
                for j, a in enumerate(chi[t]):
                    check[j] += w*a
            assert check == [0]*n + [1], (n, m, k, check)

            # QH* = C, with Q_d = (-1)^d (1 + ... + x^d), C_d = (-x)^d.
            h = [0]*n + [(-1)**n]
            for (p, c), w in types.items():
                if p == n:
                    continue
                d = n - p
                for j, a in enumerate(H[p, c]):
                    v = -((-1)**d)*w*a
                    for i in range(j, j + d + 1):
                        h[i] += v
            assert h.pop() == 0
            assert h == h[::-1] and h[0] == (-1)**n * chi[n, k][0]
            H[n, k] = h
            if n in rows:
                g = gamma(h)
                cert = sturm(g)
                rows[n][m, k] = g
                stats[n][cert] += 1
                if cert[1] != cert[2] - cert[3]:
                    failures.append(((n, m, k), g, cert))

print("Certificates (degree, square-free degree, V(-inf), V(0)):")
for n in ranks:
    print(n, dict(stats[n]))
print("Total:", sum(sum(t.values()) for t in stats.values()), "deficits:", len(failures))
for item in failures:
    print("COUNTEREXAMPLE (n,m,k), ascending Gamma, certificate:", item)
for n, m, k in [(7, 2, 0), (7, 2, 3), (7, 2, 7), (20, 31, 10)]:
    print("Control (n,m,k), ascending Gamma:", (n, m, k), rows[n][m, k])

def eval_sign(g, q):
    a, b = q.numerator, q.denominator
    acc, scale = g[-1], 1
    for v in reversed(g[:-1]):
        scale *= b
        acc = a*acc + v*scale
    return sign(acc)

grid = sorted({-Fraction(a, 2**b) for a in range(1, 65) for b in range(24)}
              | {-Fraction(2**b) for b in range(7, 24)})
for n in ranks:
    curves = rows[n]
    affine = all(len(curves[m, k]) == len(curves[m, 0]) and
                 all(n*v == (n-k)*a + k*b for v, a, b in
                     zip(curves[m, k], curves[m, 0], curves[m, n]))
                 for m, k in curves)
    print("n =", n, "all Gamma coefficients affine in k:", affine)
    d = (n - 1)//2
    if all(len(g) == d + 1 for g in curves.values()):
        cuts = []
        test = [g for (m, k), g in curves.items() if not affine or k in (0, n)]
        for q in grid:
            if len(cuts) == d - 1:
                break
            wanted = (-1)**(d - len(cuts) - 1)
            if all(eval_sign(g, q) == wanted for g in test):
                cuts.append(q)
        if len(cuts) == d - 1:
            print("Common alternating-sign cuts between -inf and 0:", *cuts)
```
