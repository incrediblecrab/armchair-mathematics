```python
import numpy as np
import sympy as s

x = s.symbols("x")

def trim(a):
    i = 0
    while i < len(a) and a[i] == 0:
        i += 1
    return a[i:]

def gcd_and_resultant(coeff, q):
    a = trim(coeff % q)
    m = len(a) - 1
    b = trim(a[:-1] * np.arange(m, 0, -1, dtype=np.int64) % q)
    res = 1
    while len(b) > 1:
        m, n = len(a) - 1, len(b) - 1
        lc = int(b[0])
        inv = pow(lc, -1, q)
        while len(a) >= len(b):
            k = int(a[0]) * inv % q
            a[:len(b)] = (a[:len(b)] - k*b) % q
            a = trim(a)
        if not len(a):
            return (b * inv % q).tolist(), 0
        r = len(a) - 1
        res = res * (-1 if m*n % 2 else 1) * pow(lc, m-r, q) % q
        a, b = b, a
    if not len(b):
        return (a * pow(int(a[0]), -1, q) % q).tolist(), 0
    return [1], res * pow(int(b[0]), len(a)-1, q) % q

for p in (23, 251):
    n, m = 35*p, 39*p
    S = s.cyclotomic_poly(n, x, polys=True) + s.cyclotomic_poly(m, x, polys=True)
    c = np.array(S.all_coeffs(), dtype=np.int64)
    assert S.degree() == 24*(p-1) and int(c[0]) == int(c[-1]) == 2
    print("p, indices, degree, S(+1), S(-1):", p, (n, m), S.degree(), S.eval(1), S.eval(-1), flush=True)
    for q in (p, 17, 5, 11, 19, 29, 31, 37, 41, 43):
        g, res = gcd_and_resultant(c, q)
        print("  q, monic gcd (descending residues), resultant:",
              q, g if len(g) <= 33 else ("degree", len(g)-1), res, flush=True)
        if q != p and g == [1]:
            break
    else:
        G = S.gcd(S.diff()).primitive()[1]
        print("rational gcd factorization:", G.factor_list(), flush=True)
        for D, e in G.factor_list()[1]:
            print("D, multiplicity in S, cyclotomic:", D.as_expr(), e+1, D.is_cyclotomic)
            if not D.is_cyclotomic:
                Q = S.exquo(D**2)
                assert D**2 * Q == S
                print("exact quotient descending coefficients:", Q.all_coeffs())
```
