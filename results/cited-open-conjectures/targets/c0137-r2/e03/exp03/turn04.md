```python
import sympy as sp

x = sp.symbols("x")
X = sp.Poly(x, x, domain=sp.ZZ)
one = X**0

def cyc(n):
    return sp.cyclotomic_poly(n, x, polys=True).set_domain(sp.ZZ)

def coeffmod(f, n):
    return sp.Poly.from_dict({k: int(v) % n for k, v in f.terms()}, x, domain=sp.ZZ)

def frob(v, steps, modulus, n):
    for _ in range(steps):
        v = coeffmod((v*v).rem(modulus), n)
    return v

q, b, c = X**2+X+1, X**3+X+1, X**3+X**2+1
for r in (41, 47, 53, 59, 71):
    phi = cyc(15*r)
    for P, u, j in ([(q, 3, 1), (b, 7, 1), (c, 7, 2)] if r == 41 else [(q, 3, 1)]):
        d = P.degree()
        a = next(i for i in range(14, 14+d) if (i-1) % d == j)
        D = 1 << (a-1)
        C, orders = one, []
        for i in range(6):
            k = u << i
            assert (D << d) % k == D % k
            ck = cyc(k)
            if (phi + 1 + X**(D % k)).rem(ck).is_zero:
                C *= ck
                orders.append(k)

        # C divides S exactly throughout this exponent class. A repeated
        # non-cyclotomic factor h stays repeated in S/C. If P divides h mod 2,
        # then P^2 divides h^2 mod 4, since h = P*U + 2*V over the integers.
        M = C * P**2
        v = frob(X, a-1, M, 4)
        assert frob(v, d, M, 4) == v
        residue = coeffmod((phi + 1 + v).rem(M), 4)
        quotient, remainder = residue.div(C)
        assert coeffmod(remainder, 4).is_zero
        print("r, P, first a>=14, step, stripped orders, (S/C) mod (4,P^2):",
              r, P.as_expr(), a, d, orders, coeffmod(quotient, 4).as_expr(), flush=True)
```
