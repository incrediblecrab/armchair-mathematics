```python
import sympy as S
from itertools import product

w, x, y, t, s, j = S.symbols("w x y t s j")
q = S.symbols("q")
m, h, B = S.symbols("m h B")
K = q*q + q + 1
def C2(z): return z*(z-1)/2
def C3(z): return z*(z-1)*(z-2)/6
b = q*t + m
a = q*b + h
V = a**3-B**3-q*K*b**3-q*q*K*t*t*(3*(a-(q+1)*b)+2*q*t)-q*s*s*(3*(h-B)+2*q*s)
X6 = (6*(C3(a-1)-C3(B)-q*K*C3(b)
          -q*q*K*(C2(t)*(a-(q+1)*b+2*q-1)+2*q*C3(t))
          -q*(C2(s)*(h-B+2*q-1)+2*q*C3(s)))).expand()
def summary(label, f, subs):
    f = S.Poly(f.subs(subs, simultaneous=True), w,x,y,t,s,j)
    neg = [(p,v) for p,v in f.terms() if v<0]
    print(label, "constant", f.coeff_monomial(1), "terms", len(f.terms()),
          "negative", len(neg), "first", neg[:4])

# Necessary two-rank interval bounds give m>=max(t,s), h>=max(B,m), B>=qs/2.
# Check if replacing B by h and then lowering h,m can only decrease each sign.
for label, f in (("V",V), ("6X",X6)):
    diff = S.expand(f - f.subs(B,B+1))
    summary(label+" decrease from raising B", diff, {q:4+2*w,B:(2+w)*(1+s)+x,s:1+s})
    g = f.subs(B,h).expand()
    diff = S.expand(g.subs(h,h+1)-g)
    summary(label+" increase from raising h", diff, {q:4+2*w,m:t+x,h:t+x+y})
    diff = S.expand(g.subs(m,m+1)-g)
    summary(label+" increase from raising m within m<=h", diff,
            {q:4+2*w,m:t+x,h:t+x+1+y})
    # After these reductions m=max(t,s), h=max(m,qs/2).
    # In the intermediate regime use t=s+(q/2-1)*s*j/(1+j).
    # For 0<=t<=s use t=s*j/(1+j). Clear the positive denominator.
    for case,(T,M,H) in enumerate(((s*j/(1+j),s,q*s/2),
                                   (s+(q/2-1)*s*j/(1+j),t,q*s/2),
                                   (q*s/2+x,t,t)),1):
        z = g.subs({m:M,h:H},simultaneous=True).subs(t,T)
        z = S.cancel(z*(1+j)**(3 if case<3 else 0))
        summary(label+" reduced case "+str(case), z, {q:4+2*w,s:1+s})
```
