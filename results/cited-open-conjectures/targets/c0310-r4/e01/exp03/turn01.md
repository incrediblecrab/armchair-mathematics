```python
from math import comb, factorial, prod

def det(rows):
    a = [row[:] for row in rows]
    n = len(a)
    sign, prev = 1, 1
    for k in range(n - 1):
        p = next((i for i in range(k, n) if a[i][k]), None)
        if p is None:
            return 0
        if p != k:
            a[k], a[p] = a[p], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q, rem = divmod(pivot*a[i][j] - a[i][k]*a[k][j], prev)
                assert rem == 0
                a[i][j] = q
        prev = pivot
    return sign*a[-1][-1]

def hankel(mom, r):
    return det([mom[i:i+r] for i in range(r)])

def paired(n, z):
    N = n + 1
    middle = N//2 if n % 2 else 1
    return middle * prod(h*(N-h) + (N-2*h)**2*z for h in range(1, n//2+1))

def interpolate(values):
    # Newton forward differences, converted to ordinary integer coefficients.
    g = [0]*len(values)
    basis = [1]
    for k in range(len(g)):
        q, rem = divmod(values[0], factorial(k))
        assert rem == 0
        for j, v in enumerate(basis):
            g[j] += q*v
        values = [b-a for a, b in zip(values, values[1:])]
        basis = [u-k*v for u, v in zip([0]+basis, basis+[0])]
    return g

def raw(n, a, b):
    return prod(h*a + (n+1-h)*b for h in range(1, n+1))

def log10_ratio(x, y):
    if not x or not y:
        return None
    e = len(str(abs(x))) - len(str(abs(y)))
    return e - (abs(x)*10**max(-e, 0) < abs(y)*10**max(e, 0))

def test(r, s):
    S = r*(s+r-1)
    d = S//2
    ns = range(s, s+2*r-1)
    g = interpolate([hankel([paired(n, z) for n in ns], r) for z in range(d+1)])
    terms = [v*comb(S-2*j, d-j) for j, v in enumerate(g)]
    C = sum(terms)

    B = [[raw(s+2*i+2*j+1, 1, -1) for j in range(r//2)] for i in range(r//2)]
    assert d % 2 == 0 and g[d] == -det(B)**2

    # Independent central-coefficient check from the unpaired (8.4) product.
    p, L = 998244353, 128
    w = pow(3, (p-1)//L, p)
    assert L > d and pow(w, L//2, p) == p-1
    residue = 0
    for h in range(L):
        t = pow(w, h, p)
        H = hankel([raw(n, t, 1) % p for n in ns], r)
        residue += pow(w, (-h*d) % L, p)*(H % p)
    assert residue*pow(L, -1, p) % p == C % p
    if (r, s) == (2, 1):
        assert (g[d], C) == (-1, 19)
        return
    neg = -sum(v for v in terms if v < 0)
    print(f"r={r} s={s} d={d} C={C}", flush=True)
    print(f"  negative_gamma_count={sum(v < 0 for v in g)}"
          f" floor_log10_abs_C_over_top={log10_ratio(C, g[d])}"
          f" floor_log10_abs_C_over_all_negative_terms={log10_ratio(C, neg)}",
          flush=True)

test(2, 1)
for r in (6, 10, 14):
    for s in (1, 3, 5):
        test(r, s)
```
