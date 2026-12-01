```python
import sympy as s
q, k = s.symbols("q k")
g0 = (k-1)*q**14
g1 = q**5*((q**2+1)*(q**7+4*q**6+7*q**5+5*q**4+4*q**3+q**2+3*q+1)
           +(k-2)*(3*q**8+6*q**7+6*q**6+7*q**5+4*q**4+5*q**3+2*q**2+3*q+1))
g2 = q**2*(q+1)*(2*q**10+3*q**9+6*q**8+9*q**7+13*q**6+11*q**5+11*q**4+5*q**3+5*q**2+2*q+1
                 +(k-2)*(q**9+3*q**8+5*q**7+7*q**6+6*q**5+6*q**4+3*q**3+4*q**2+2*q+1))

# Seek a common negative argument -n/d at which the gamma polynomial
# is negative at both endpoints. Affinity in k then certifies all k.
for n, d in [(q, 3), (q**3, 1+3*q**2), (q**3, 3*(1+q**2)),
             (q**3, (1+q)*(1+3*q)), (2*q, 5)]:
    rows = []
    for end in (2, q+1):
        p = s.Poly((d*n*g1 - d**2*g0 - n**2*g2).subs(k, end), q)
        v = min(m[0] for m, c in p.terms())
        p = p.exquo(s.Poly(q**v, q))
        for shift in (0, 1, 2):
            c = s.Poly(p.as_expr().subs(q,q+shift), q).all_coeffs()[::-1]
            if min(c) >= 0 and c[0] > 0:
                rows.append((v, shift, c))
                break
    if len(rows) == 2:
        print("separator:", -n/d, "; endpoint certificates (power of q, shift, ascending coefficients):", rows)
```
