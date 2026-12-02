```python
from math import comb
import sympy as S

z, u = S.symbols("z u")
for d, r in [(11, 6), (10, 5)]:
    # Form 2^d d! i^(-d) H(-1/2+i*z/2) directly from the Ehrhart numerator.
    h = [comb(d,j)**2 - (2*r*comb(d-2,j-1) if 0 < j < d else 0)
         for j in range(d+1)]
    raw = S.Poly(0, z, domain=S.ZZ_I)
    for j, a in enumerate(h):
        p = S.Poly(a*(-S.I)**d, z, domain=S.ZZ_I)
        for k in range(1, d+1):
            p *= S.Poly(S.I*z + 2*(k-j)-1, z, domain=S.ZZ_I)
        raw += p
    F = raw.set_domain(S.ZZ)
    assert all(k % 2 == d % 2 for (k,), v in F.terms())
    content, Q = S.Poly.from_dict({(k//2,): v for (k,), v in F.terms()},
                                   (u,), domain=S.ZZ).primitive()
    assert S.expand(content*z**(d%2)*Q.as_expr().subs(u,z**2)-F.as_expr()) == 0
    chain = Q.to_field().sturm()
    s0 = [int(S.sign(p.eval(0))) for p in chain]
    si = [int(S.sign(p.LC())) for p in chain]
    def variations(s):
        s = [v for v in s if v]
        return sum(a != b for a,b in zip(s,s[1:]))
    print("d,r,content,Q:",d,r,content,Q.as_expr())
    print("Sturm degrees:",[p.degree() for p in chain],"signs at 0,+inf:",s0,si,
          "positive roots:",variations(s0)-variations(si))
```
