```python
import sympy as s

t = s.symbols('t')
Q, F = s.Rational, s.factor
r = 8-4*t
H = (-6+3*t/11, -7*t/11)
G = (-3*t/13, -3-5*t/13)
Z = (9*r/(5*(r-1)), 3/(r-1))
L = (-6*r/(r-1), 14/(r-1))
Y = (7*r*H[0]/(7*(r-1)+H[1]), s.Integer(7))
T1 = (Q(1001376,91595), Q(4725,2617))
T2 = (Q(581472,52115), Q(2070,1489))
det = lambda x,y: F(x[0]*y[1]-x[1]*y[0])

# Exact interval bound: express numerator and denominator at a common degree
# in the Bernstein basis on [0,1/4]. Positive denominator coefficients make
# their quotient a convex combination of the coefficientwise quotients.
def lower(f):
    n,d = [s.Poly(a,t,domain=s.QQ) for a in s.fraction(F(f))]
    if d.eval(0)<0:
        n,d = -n,-d
    m = max(n.degree(),d.degree())
    def coeffs(p):
        return [sum(p.nth(k)*Q(1,4)**k*s.binomial(i,k)/s.binomial(m,k)
                    for k in range(i+1)) for i in range(m+1)]
    a,b = coeffs(n),coeffs(d)
    assert min(b)>0
    return m,min(x/y for x,y in zip(a,b))

def tree(W):
    X = [H,G,W,Z]
    p,J = [None]*4,{(0,1):s.Integer(1)}
    for i,k,a in [(0,2,1),(1,3,-1)]:
        f = (a*(H[0]-G[0]), a*(H[1]-G[1])/r)
        d = det(X[i],X[k])
        p[i],p[k] = F(det(f,X[k])/d),F(det(X[i],f)/d)
        J[i,k] = F(r*p[k]*X[k][1]/(X[k][1]-X[i][1]))
    for q in p+list(J.values()):
        assert lower(q)[1]>0
    den = F(sum(p))
    return [F(sum(pi*x[k]**2 for pi,x in zip(p,X))/den) for k in (0,1)]

DY,DL = tree(Y),tree(L)
mix = [F((1-2*t)*y+2*t*l) for y,l in zip(DY,DL)]
for name,D,T in [('mixture',mix,T1),('L-tree',DL,T2)]:
    print(name)
    for k in (0,1):
        gap = F((D[k]-T[k])/t)
        deg,lb = lower(gap)
        print(' coordinate',k,'Bernstein degree',deg,'exact lower bound on gain/t:',lb)
        assert lb>Q(1,4)
    print(' exact moments at 1/8:',tuple(F(q.subs(t,Q(1,8))) for q in D))
print('L-tree moments as rational functions:',DL)
print('Both dictionary witnesses gain strictly more than t/4 in BOTH coordinates throughout 0<t<=1/4.')
```
