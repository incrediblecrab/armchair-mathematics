```python
import sympy as sp

y = sp.symbols("y")
Y = sp.Poly(y, y, domain=sp.ZZ)

for m in (55, 85, 187, 385):
    coeff = sp.cyclotomic_poly(m, y, polys=True).all_coeffs()[::-1]
    A, B, C = [sp.Poly.from_list(coeff[j::3][::-1], y, domain=sp.ZZ)
               for j in range(3)]
    K = B**3 - Y*C**3
    unit, fs = K.factor_list()
    eligible = []
    print("m =", m, "K factorization: unit =", unit)
    for h, e in fs:
        bad = (Y*C).rem(h).is_zero
        torsion = h.is_cyclotomic
        print(" factor", h.as_expr() if h.degree() <= 8 else f"h_{h.degree()}",
              "multiplicity", e, "divides yC", bad, "cyclotomic", torsion)
        if not (bad or torsion):
            eligible.append(h)
    for h in eligible:
        # If h divides H_r, then for every b with h(b)=0 mod ell and C(b)!=0,
        # u=b^r must solve u^2+u+1=M (r prime, r!=3). A nonsquare
        # discriminant at even one such b excludes this h for every such r.
        found = False
        for ell in sp.primerange(5, 2000):
            for b in range(1, ell):
                if int(h.eval(b)) % ell:
                    continue
                a, v, c = [int(f.eval(b)) % ell for f in (A, B, C)]
                d = (b*b+b+1) % ell
                if not (c and d):
                    continue
                M = d*(v*v*pow(c, -1, ell)-a) % ell
                disc = (4*M-3) % ell
                leg = pow(disc, (ell-1)//2, ell)
                # For r=3 the quotient formula does not apply; test Phi_9 itself.
                H3 = ((a+pow(b,6,ell)+pow(b,3,ell)+1)*c-v*v) % ell
                if leg != ell-1 or not H3:
                    continue
                print(" ALL-PRIME EXCLUSION:", dict(deg=h.degree(), ell=ell, b=b,
                      h_mod=0, A=a, B=v, C=c, Phi3=d, M=M, disc=disc,
                      Euler=leg, H3=H3), flush=True)
                found = True
                break
            if found:
                break
        if not found:
            print(" no nonsquare witness through 1999 for degree", h.degree())
```
