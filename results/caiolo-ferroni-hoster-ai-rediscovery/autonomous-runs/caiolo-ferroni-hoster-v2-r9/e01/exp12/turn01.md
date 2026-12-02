```python
from math import comb
from itertools import accumulate
from collections import Counter
import sympy as sp

x = sp.Symbol("x")

def dual_uniform(r, n):
    # Row i aggregates over upper flats of each rank above one fixed i-flat.
    Z = [[0] * (r + 1) for _ in range(r + 1)]
    for i in range(r + 1):
        for j in range(i, r):
            Z[i][j] = comb(n - i, j - i)
        Z[i][r] = 1

    M = [[0] * (r + 1) for _ in range(r + 1)]
    for i in range(r + 1):
        M[i][i] = 1
        for j in range(i + 1, r + 1):
            M[i][j] = -sum(M[i][k] * Z[k][j] for k in range(i, j))

    # Solve bar(K) h = -e_r; store polynomial coefficients in ascending order.
    h = [None] * (r + 1)
    h[r] = [1]
    for i in reversed(range(r)):
        h[i] = [0] * (r - i)
        for j in range(i + 1, r + 1):
            d = j - i
            # chi = M Z^rev, so reversal puts the k-term at degree k-i.
            K = [(-1)**d * M[i][k] * Z[k][j] for k in range(i, j + 1)]
            assert sum(K) == 0, (r, n, i, j, K)
            quotient = [-s for s in accumulate(K[:-1])]  # K/(x-1)
            for a, u in enumerate(quotient):
                for b, v in enumerate(h[j]):
                    h[i][a + b] += u * v
    return h[0]

def eulerian_rows(limit):
    rows = [[1]]
    for m in range(1, limit + 1):
        prev = rows[-1] + [0]
        rows.append([(k + 1) * prev[k] + ((m - k) * prev[k-1] if k else 0)
                     for k in range(m)])
    return rows

A = eulerian_rows(16)

def prop_6_9(r, n):
    if not r:
        return [1]
    out = [comb(n - 1, r - 1)] + [0] * (r - 1)
    for j in range(r - 1):
        w = comb(n, j) * comb(n - j - 1, r - j - 1)
        for k, a in enumerate(A[j]):
            for t in range(1, r - j):
                out[k + t] += w * a
    return out

def variations(values):
    signs = [v > 0 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_negative(f):
    seq = [f, f.diff()]
    while True:
        a, b = seq[-2:]
        # Positive leading coefficient makes prem a positive multiple of rem.
        rem = -a.prem(b if b.LC() > 0 else -b)
        if rem.is_zero:
            break
        seq.append(rem.primitive()[1])
    return (variations([(-1)**p.degree() * p.LC() for p in seq]),
            variations([p.eval(0) for p in seq]))

cases = [(r, n) for n in range(17) for r in range(n + 1)]
cases += [(r, n) for n in (32, 1000) for r in range(1, 13)]
stats = Counter()
for r, n in cases:
    c = dual_uniform(r, n)
    assert c == prop_6_9(r, n), ("Proposition 6.9 mismatch", r, n, c)
    if n == r:
        assert c == A[r], ("Eulerian mismatch", r, c, A[r])
        stats["Eulerian matches including rank zero"] += 1
    assert c == c[::-1] and min(c) > 0, (r, n, c)
    p = sp.Poly.from_list(c[::-1], x, domain=sp.ZZ)
    assert p.degree() == max(0, r - 1)
    cert = [(f.degree(), m, *sturm_negative(f)) for f, m in p.sqf_list()[1]]
    neg = sum(m * (vminus - vzero) for _, m, vminus, vzero in cert)
    if neg != p.degree():
        print("DEFICIT: (r,n), ascending coefficients, factor certificates:",
              (r, n), c, cert)
    stats["Sturm deficits"] += int(neg != p.degree())
    stats["negative roots with multiplicity"] += neg
    stats["polynomials with repeated roots"] += int(any(m > 1 for _, m, _, _ in cert))
    stats["rank-zero cases" if r == 0 else "positive-rank cases"] += 1
    if (r, n) in {(0, 0), (1, 16), (3, 4), (5, 8), (6, 6), (8, 32)}:
        print(f"U_{{{r},{n}}}: coefficients={c}; "
              f"(factor degree, multiplicity, V(-inf), V(0))={cert}")
print("Ranges: 0 <= r <= n <= 16; also n in {32,1000}, 1 <= r <= 12")
print("Proposition 6.9 matches:", len(cases))
print(dict(stats))
```
