```python
import sympy as S

q, t, s, m, h, B = S.symbols("q t s m h B")
w, u, v, j = S.symbols("w u v j")
K = q*q + q + 1
b, a = q*t + m, q*(q*t + m) + h
C2 = lambda z: z*(z-1)/2
C3 = lambda z: z*(z-1)*(z-2)/6
V = a**3 - B**3 - q*K*b**3
X = C3(a-1) - C3(B) - q*K*C3(b)
for n, c, delta in [(q*q*K, t, h-m), (q, s, h-B)]:
    V -= n*c**2*(3*delta + 2*q*c)
    X -= n*(C2(c)*(delta+2*q-1) + 2*q*C3(c))

def cert(name, expr):
    p = S.Poly(expr, w, u, v, j)
    neg = [(mon, c) for mon, c in p.terms() if c < 0]
    print(name, "terms", len(p.terms()), "constant", p.coeff_monomial(1),
          "negative coefficients", len(neg), neg[:3])

for label, f in [("V", V), ("6X", 6*X)]:
    # B can be raised to h: the losses are 3B^2+3B+1-3qs^2
    # and 6*(C2(B)-q*C2(s)), respectively, nonnegative for B>=qs/2.
    g = f.subs(B, h).expand()
    diff = (g.subs(m, m+1)-g).expand()
    cert(label+" m increment", diff.subs({m:t+u, h:t+u+1+v}, simultaneous=True)
         .subs(t,j).subs(q,4+2*w))
    # For h increments, split m=t+u>=1 into t>=1 or t=0,m>=1.
    diff = (g.subs(h, h+1)-g).expand()
    for T,M in [(1+j,1+j+u),(0,1+u)]:
        cert(label+" h increment t="+str(T),
             diff.subs({m:M,h:M+v,t:T},simultaneous=True).subs(q,4+2*w))

    lo = S.factor(g.subs({s:1,t:0,m:1,h:q/2},simultaneous=True))
    print(label, "proposed sharp lower bound for s>=1:", lo)
    # First lower m, holding h fixed; then lower h.
    # Subtract the proposed minimum BEFORE clearing denominators.
    for name,T,M,H,den in [
        ("t<=s",s*j/(1+j),s,q*s/2,(1+j)**3),
        ("s<=t<=qs/2",s+(q/2-1)*s*j/(1+j),t,q*s/2,(1+j)**3),
        ("qs/2<=t",q*s/2+j,t,t,1),
    ]:
        z = S.cancel((g.subs({m:M,h:H},simultaneous=True).subs(t,T)-lo)*den)
        cert(label+" sharp gap "+name,z.subs({q:4+2*w,s:1+u},simultaneous=True))

    # Unmarked boundary of the very same height family.
    for name,T,M in [("t>=1",1+j,1+j),("t=0,m>=1",0,1)]:
        z = g.subs({s:0,t:T,m:M,h:M},simultaneous=True)
        cert(label+" s=0 "+name,z.subs(q,4+2*w))
    # If t=s=m=0, then b=0; bigness gives a>B and X=C3(a-1)-C3(B)>=0.
```
