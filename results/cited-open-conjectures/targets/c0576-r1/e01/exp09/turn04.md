```python
import sympy as S

q, a, B, b, t, s, m, h = S.symbols("q a B b t s m h")
w, u, v, j = S.symbols("w u v j")
K = q*q + q + 1
C2 = lambda z: z*(z-1)/2
C3 = lambda z: z*(z-1)*(z-2)/6
V = a**3 - B**3 - q*K*b**3
X6 = 6*(C3(a-1) - C3(B) - q*K*C3(b))
for n, c, H in [(q*q*K, t, (q+1)*b), (q, s, B+q*b)]:
    V -= n*c*c*(3*(a-H) + 2*q*c)
    X6 -= 6*n*(C2(c)*(a-H+2*q-1) + 2*q*C3(c))

# Regression at nonzero t: the affine-line delta is h-m-q*t, NOT h-m.
point = {q:4, a:22, B:2, b:5, t:1, s:1}
assert (V.subs(point), X6.subs(point)) == (444, 2940)

def cert(label, expr):
    p = S.Poly(expr.subs(q, 4+w), w, u, v, j)
    neg = [(mon, c) for mon, c in p.terms() if c < 0]
    print(label, "constant", p.coeff_monomial(1), "terms", len(p.terms()),
          "negative", len(neg), neg[:2])

for name, f in [("V", V), ("6X", X6)]:
    f = f.subs({a:q*(q*t+m)+h, b:q*t+m}, simultaneous=True).expand()
    # Relax B upwards to h, using B >= qs/2 and h >= B.
    cert(name+" B loss", (f-f.subs(B,B+1)).expand()
         .subs(B,q*s/2+u).subs(s,1+j))
    g = f.subs(B,h).expand()
    # Lower t to zero holding m,h fixed. Then lower m to s, then h to qs/2.
    for variable, poly, values in [
        (t, g, {t:j, m:j+u, h:j+u+v}),
        (m, g.subs(t,0), {m:1+u, h:1+u+v}),
        (h, g.subs(t,0), {m:1+u, h:1+u+v}),
    ]:
        derivative = S.diff(poly,variable).subs(values,simultaneous=True)
        cert(name+" derivative "+str(variable), derivative)
        if variable == t:
            print("  derivative / q^2 =", S.collect(S.expand(derivative/q**2),[u,v]))
    boundary = g.subs({t:0,m:s,h:q*s/2},simultaneous=True).expand()
    lo = S.factor(boundary.subs(s,1))
    print(name, "marked minimum", lo)
    cert(name+" boundary gap", (boundary-lo).subs(s,1+u))
    print(name, "s=0,m>=1 lower bound",
          S.factor(g.subs({s:0,t:0,m:1,h:1},simultaneous=True)))
```
