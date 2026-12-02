```python
import sympy as sp

x = sp.symbols("x")
F = sp.Poly
q = F(x**2 + x + 1, x, domain=sp.ZZ)
b = F(x**3 + x + 1, x, domain=sp.ZZ)
c = F(x**3 + x**2 + 1, x, domain=sp.ZZ)

# If P divides h mod 2, write h = P*u + 2*v. Then h^2 = P^2*u^2 mod 4.
# Thus every repeated h forces divisibility by the square of ANY monic lift P mod 4.
# Where Phi_3 already divides S over Z, apply this test to S/Phi_3 instead.
def reduce4(f, modulus):
    f = f.rem(modulus)
    return F.from_dict({k: int(v) % 4 for k, v in f.terms()}, x, domain=sp.ZZ)

for r in (41, 47, 53, 59, 71):
    phi = sp.cyclotomic_poly(15*r, x, polys=True).set_domain(sp.ZZ)
    for P, j in ([(q, 1), (b, 1), (c, 2)] if r == 41 else [(q, 1)]):
        strip = P == q
        if strip:
            # At every quadratic hit, a is even, so x^D = x^2 mod Phi_3.
            assert (phi + 1 + F(x**2, x)).rem(q).is_zero
        M = P**(2 + int(strip))
        base = reduce4(phi + 1, M)
        v = reduce4(F(x**2, x), M)
        seen, hits = {}, []
        a = 2
        while (v, (a-1) % P.degree()) not in seen:
            seen[v, (a-1) % P.degree()] = a
            if (a-1) % P.degree() == j:
                residue = reduce4(base + v, M)
                if strip:
                    residue = residue.exquo(q) if residue.rem(q).is_zero else reduce4(
                        F.from_list([int(t) if int(t) < 2 else int(t)-4
                                     for t in residue.all_coeffs()], x), M)
                # The actual pass/fail criterion is S = 0 mod (4, P^(2+strip)).
                hits.append((a, reduce4(base + v, M).as_expr()))
            v = reduce4(v*v, M)
            a += 1
        start = seen[v, (a-1) % P.degree()]
        print("r, P, strip_Phi3:", r, P.as_expr(), strip,
              "| periodic from a, period:", start, a-start,
              "| mod-2 hits (representative a, S mod (4,P^(2+strip))):", hits,
              flush=True)
```
