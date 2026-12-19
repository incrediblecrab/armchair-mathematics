```python
from collections import Counter
import numpy as np
import sympy as sp

x = sp.Symbol("x")

# In F_2[x], bit i is the coefficient of x^i.
def rem2(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length() - g.bit_length())
    return f

def divexact2(f, g):
    q = 0
    while f.bit_length() >= g.bit_length():
        k = f.bit_length() - g.bit_length()
        q ^= 1 << k
        f ^= g << k
    assert f == 0
    return q

def gcd2(f, g):
    while g:
        f, g = g, rem2(f, g)
    return f

def deriv2(f):
    return sum(((f >> i) & 1) << (i-1) for i in range(1, f.bit_length(), 2))

def square2(f):
    return sum(1 << (2*i) for i in range(f.bit_length()) if (f >> i) & 1)

def factor2(f):
    if f == 1:
        return []
    df = deriv2(f)
    if not df:
        root = sum(((f >> (2*i)) & 1) << i for i in range((f.bit_length()+1)//2))
        assert square2(root) == f
        return factor2(root) * 2
    g = gcd2(f, df)
    if g != 1:
        return factor2(g) + factor2(divexact2(f, g))

    # Berlekamp: split the squarefree f by a basis of ker(Frobenius - I).
    pivots, parts = {}, [f]
    for i in range(f.bit_length()-1):
        u = 1 << i
        w = rem2(1 << (2*i), f) ^ u
        while w:
            k = w.bit_length()
            if k not in pivots:
                pivots[k] = (w, u)
                break
            v, t = pivots[k]
            w, u = w ^ v, u ^ t
        else:
            split = []
            for h in parts:
                g = gcd2(h, u)
                split.extend([g, divexact2(h, g)] if 1 < g < h else [h])
            parts = split
    assert len(parts) == f.bit_length()-1-len(pivots)
    return parts

def gcd_degree_mod_p(s, t, p):
    def trim(v):
        nz = np.flatnonzero(v)
        return v[:int(nz[-1])+1] if len(nz) else v[:0]
    A, B = (trim(np.array(v, dtype=np.int64) % p) for v in (s, t))
    while len(B):
        n = len(B)
        inv = pow(int(B[-1]), -1, p)
        for k in range(len(A)-n, -1, -1):
            c = int(A[k+n-1]) * inv % p
            if c:
                A[k:k+n] = (A[k:k+n] - c*B) % p
        A, B = B, trim(A[:n-1])
    return len(A)-1

total = screened = coprime = nonconstant = 0
for r in sp.primerange(37, 74):
    m = 15*r
    phi = list(map(int, sp.cyclotomic_poly(m, x, polys=True).all_coeffs()[::-1]))
    f = sum((c & 1) << i for i, c in enumerate(phi))
    df = deriv2(f)
    factors = Counter(factor2(df))
    rows, classes = [], []
    check = df
    for P, mult in sorted(factors.items()):
        for _ in range(mult):
            check = divexact2(check, P)
        d = P.bit_length()-1
        alpha, beta = rem2(2, P), rem2(1 ^ f, P)
        v, orbit = alpha, []
        for j in range(d):
            orbit.append(v)
            v = rem2(square2(v), P)
        assert v == alpha and len(set(orbit)) == d
        j = orbit.index(beta) if beta in orbit else None
        rows.append((hex(P), mult, d, j))
        if j is not None:
            classes.append((d, j))
    assert check == 1
    print("r =", r, "factors (bitmask, multiplicity, degree, j or None):", rows, flush=True)

    certs = []
    for a in range(2, 14):
        D = 1 << (a-1)
        if D == len(phi)-1:
            continue
        total += 1
        hit = any((a-1) % d == j for d, j in classes)
        assert hit == (gcd2((1 << D) ^ 1 ^ f, df) != 1)
        if not hit:
            screened += 1
            continue
        s = phi + [0]*max(0, D+1-len(phi))
        s[0] += 1
        s[D] += 1
        t = [(i-D)*c for i, c in enumerate(phi)]
        t[0] -= D
        for p in sp.primerange(3, 80):
            if gcd_degree_mod_p(s, t, p) == 0:
                # S is monic: this certifies the exact monic Q[x] gcd is 1.
                certs.append((a, p, 1))
                coprime += 1
                break
        else:
            S, T = (sp.Poly.from_list(v[::-1], gens=x, domain=sp.QQ) for v in (s,t))
            G = S.gcd(T).monic()
            certs.append((a, "Q", str(G.as_expr())))
            if G.degree():
                nonconstant += 1
                for h, e in G.factor_list()[1]:
                    quotient = S.exquo(h**2)
                    assert quotient * h**2 == S
                    print("WITNESS n,m =", 2**a, m, "h =", h.as_expr(),
                          "multiplicity in G =", e, "S mod h^2 = 0", flush=True)
            else:
                coprime += 1
    print("survivors (a, certificate prime or Q, exact monic G):", certs, flush=True)
print("eligible, excluded mod 2, survivors with G=1, nonconstant G:",
      total, screened, coprime, nonconstant)
```
