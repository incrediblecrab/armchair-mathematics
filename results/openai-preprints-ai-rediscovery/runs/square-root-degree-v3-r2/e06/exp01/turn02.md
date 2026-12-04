```python
import sympy as S
from math import comb
u,s,c = S.symbols('u s c', nonnegative=True)
# x^2=(1+u)*s, y^2=u*(1-s) on the ellipse with foci +-1.
X=(1+u)*s
Y=u*(1-s)
# Re Q(x+iy)=x*A/8, Im Q(x+iy)=y*B/8
A=17-18*(X-3*Y)+9*(X**2-10*X*Y+5*Y**2)
B=17-18*(3*X-Y)+9*(5*X**2-10*X*Y+Y**2)
for c0 in [2,3,S.Rational(7,2)]:
    v=S.cancel(((1+c0*u)**5-1)/c0)
    # Clear the ellipse containment denominators, including the zero at u=0.
    F=S.Poly(S.cancel((64*v*(1+v)-v*X*A**2-(1+v)*Y*B**2)/u),u)
    H=[S.Poly(a,s) for a in reversed(F.all_coeffs())]
    def bern(p,l,r):
        q=S.Poly(p.as_expr().subs(s,l+(r-l)*s),s); n=q.degree()
        if n<0:return [0]
        return [sum(q.nth(k)*S.Rational(comb(j,k),comb(n,k)) for k in range(j+1)) for j in range(n+1)]
    for m in [1,2,4,8,16]:
        neg=[]
        for i,p in enumerate(H):
            for j in range(m):
                b=bern(p,S.Rational(j,m),S.Rational(j+1,m))
                if min(b)<0:neg.append((i,j,round(float(min(b)),3)))
        print('c',c0,'subintervals',m,'#negative slices',len(neg),'first',neg[:5])
        if not neg:break
```

