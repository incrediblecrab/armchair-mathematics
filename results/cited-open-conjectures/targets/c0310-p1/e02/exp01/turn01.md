```python
from functools import cache
from itertools import combinations
from math import factorial, prod
from operator import floordiv

try:
    import gmpy2
except ImportError:
    gmpy2 = None

def det(A, divide=floordiv):
    n = len(A)
    prev = sign = 1
    for t in range(n - 1):
        if not A[t][t]:
            u = next((i for i in range(t + 1, n) if A[i][t]), None)
            if u is None:
                return 0
            A[t], A[u] = A[u], A[t]
            sign = -sign
        pivot, top = A[t][t], A[t]
        for i in range(t + 1, n):
            row, left = A[i], A[i][t]
            for j in range(t + 1, n):
                v = pivot * row[j] - left * top[j]
                row[j] = v if prev == 1 else divide(v, prev)
        prev = pivot
    return sign * A[-1][-1]

@cache
def f(n, q):
    return prod(n + 1 - h + h*q for h in range(1, n + 1))

def at(J, q):
    return det([[f(i+j, q) for j in J] for i in range(len(J))])

def packed(J, D, w):
    r = len(J)
    if gmpy2 is not None:
        vals = {}
        for n in {i+j for i in range(r) for j in J}:
            v = gmpy2.mpz(1)
            for h in range(1, n + 1):
                v = ((h*v) << w) + (n+1-h)*v
            vals[n] = v
        return int(det([[vals[i+j] for j in J] for i in range(r)], gmpy2.divexact))
    # Evaluate F(2**w) by exact Newton interpolation, avoiding giant integer divisions.
    layer = [at(J, x) for x in range(D+1)]
    newton = []
    for t in range(D+1):
        c, rem = divmod(layer[0], factorial(t))
        assert rem == 0
        newton.append(c)
        layer = [b-a for a, b in zip(layer, layer[1:])]
    z = 0
    for t in reversed(range(D+1)):
        z = (z << w) - t*z + newton[t]
    return z

def independent(J, k):
    # Work directly modulo q**(k+1); all leading pivots have nonzero constant term.
    r = len(J)
    vals = {}
    for n in {i+j for i in range(r) for j in J}:
        v = [1] + [0]*k
        for h in range(1, n+1):
            for d in range(min(k, h), 0, -1):
                v[d] = (n+1-h)*v[d] + h*v[d-1]
            v[0] *= n+1-h
        vals[n] = v
    A = [[vals[i+j] for j in J] for i in range(r)]
    prev = [1] + [0]*k
    for t in range(r-1):
        p = A[t][t]
        assert p[0] != 0
        for i in range(t+1, r):
            a = A[i][t]
            for j in range(t+1, r):
                b, c = A[t][j], A[i][j]
                out = []
                for d in range(k+1):
                    v = sum(p[u]*c[d-u] - a[u]*b[d-u] for u in range(d+1))
                    v -= sum(prev[u]*out[d-u] for u in range(1, d+1))
                    q, rem = divmod(v, prev[0])
                    assert rem == 0
                    out.append(q)
                A[i][j] = out
        prev = p
    return A[-1][-1][k]

print("F(B) method:", "direct GMP Bareiss" if gmpy2 else "exact integer Newton interpolation", flush=True)
total_minors = total_coeffs = total_zeros = 0
for r in (6, 8, 10, 12):
    I = tuple(range(r))
    counts = {name: [0, 0, 0] for name in ("control", "single", "repeated")}
    best = {}
    maxD = 0
    for s in (0, 4, 12):
        cases = {tuple(s+t for t in I): "control"}
        for g in (1, 3, 7):
            for h in (1, r//2, r-1):
                cases[tuple(s+t+g*(t >= h) for t in I)] = "single"
            cases[tuple(s+t+g*(t//2) for t in I)] = "repeated"
        assert len(cases) == 13
        for J, shape in cases.items():
            D = sum(I) + sum(J)
            M = factorial(r)*prod((i+J[-1]+1)**(i+J[-1]) for i in I)
            w = (2*M).bit_length()
            B = 1 << w
            z = packed(J, D, w)
            coeff = []
            for k in range(D+1):
                c = z & (B-1)
                if c >= B//2:
                    c -= B
                assert abs(c) <= M
                coeff.append(c)
                z = (z-c) >> w
            assert z == 0 and coeff == coeff[::-1]
            assert coeff[0] == prod(factorial(j) for j in J)*prod(v-u for u,v in combinations(J, 2))
            assert sum(coeff) == at(J, 1)
            if min(coeff) < 0:
                k = next(k for k,c in enumerate(coeff) if c < 0)
                check = independent(J, k)
                assert check == coeff[k]
                print("VERIFIED NEGATIVE: I =", I, "J =", J, "D =", D,
                      "a exponent =", k, "b exponent =", D-k, "coefficient =", check, flush=True)
                raise SystemExit
            C = counts[shape]
            C[0] += 1
            C[1] += D+1
            C[2] += coeff.count(0)
            maxD = max(maxD, D)
            candidate = min((coeff[k], J, k) for k in range(7, D//2+1))
            if shape not in best or candidate < best[shape]:
                best[shape] = candidate
            if J == (0, 1, 9, 10, 18, 19):
                print("repeated-gap example:", "I =", I, "J =", J, "D =", D,
                      "k =", D//2, "center coefficient =", coeff[D//2], flush=True)
        print("completed r,s =", r, s, flush=True)
    print("r =", r, "max D =", maxD, "(minors, coefficients, zeros) =", counts,
          "minimum for 7 <= k <= D/2 by shape (value,J,k) =", best, flush=True)
    total_minors += sum(c[0] for c in counts.values())
    total_coeffs += sum(c[1] for c in counts.values())
    total_zeros += sum(c[2] for c in counts.values())
print("TOTAL minors =", total_minors, "coefficient positions =", total_coeffs,
      "zeros =", total_zeros, "negatives = 0", flush=True)
```
