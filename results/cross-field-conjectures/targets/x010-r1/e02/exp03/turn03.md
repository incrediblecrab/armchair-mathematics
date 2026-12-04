```python
import itertools
import sympy as s
Q = s.Rational
a,d,b = V = s.symbols('a d b')
f = Q(2,3)
h = lambda u: (u+9)/6
l = lambda u: (u-7)/2
X = [(f,l(f)),(d,l(d)),(a,h(a)),(0,Q(3,2)),(b,h(b))]
T,U = 15-f,15-d
p0 = (Q(774,13)-U*Q(9,2))/(T*(T-U))
p1 = (T*Q(9,2)-Q(774,13))/(U*(T-U))
m,S,H = 1-p0-p1,-f*p0-d*p1,Q(207,13)-f*f*p0-d*d*p1
p2 = (H-b*S)/(a*(a-b))
p4 = (H-a*S)/(b*(b-a))
p0,p1,p2,p3,p4 = p = list(map(s.cancel,[p0,p1,p2,m-p2-p4,p4]))
g = 27*d+3*b-2*b*b
J = {}
J[0,3] = 27*p3/(2*T)
J[2,3] = -f*J[0,3]/a
J[0,4] = p4*g/(2*(d-f)*(15-b))
J[1,4] = p4*(2*b*b-3*b-27*f)/(2*(d-f)*(15-b))
J[0,2] = (p2*(27*d+3*a-2*a*a)/2-J[2,3]*a*(15-d))/((d-f)*(15-a))
J[1,2] = (p2*(2*a*a-3*a-27*f)/2+J[2,3]*a*T)/((d-f)*(15-a))
J[0,1] = (p0*f-sum(J[0,i]*(f-X[i][0]) for i in [2,3,4]))/(f-d)
J = {k:s.cancel(v) for k,v in J.items()}
assert all(s.cancel(sum(J.get(tuple(sorted((i,j))),0)*(X[i][q]-X[j][q])
                        for j in range(5))-p[i]*(1,3)[q]*X[i][q])==0
           for i in range(5) for q in (0,1))
assert all(s.cancel(sum(pi*fn(u,w) for pi,(u,w) in zip(p,X))-value)==0
           for fn,value in [(lambda u,w:1,1),(lambda u,w:u*u,Q(207,13)),
                            (lambda u,w:w*w,Q(51,13))])

# Make the adjacent-cell sign certificate quantitative, including all box faces.
box = [(Q(-11,3),Q(-10,3)),(Q(16,3),Q(17,3)),(Q(9),Q(28,3))]
def lower_bound(expr):
    N,D = s.fraction(s.cancel(expr))
    deg = [max(s.degree(N,x),s.degree(D,x)) for x in V]
    def transform(P):
        for x,e,(lo,hi) in zip(V,deg,box):
            P = s.Poly(P,x)
            P = s.expand(sum(c*(lo+hi*x)**n*(1+x)**(e-n) for (n,),c in P.terms()))
        return s.Poly(P,*V)
    N,D = transform(N),transform(D)
    mon = list(itertools.product(*(range(e+1) for e in deg)))
    dc = [D.coeff_monomial(t) for t in mon]
    assert all(v*dc[0]>0 for v in dc)
    return min(N.coeff_monomial(t)/v for t,v in zip(mon,dc))
bounds = [lower_bound(v) for v in p] + [
    lower_bound(v/g if k==(0,4) else v) for k,v in J.items()]
assert min(bounds)>0
print("Lower bounds for five masses:",bounds[:5])
print("Lower bounds for cables (04 divided by g):",list(zip(J,bounds[5:])))
print("Uniform lower bound for all 12 entries:",min(bounds))
at2 = {a:Q(-11,3),d:Q(17,3),b:Q(28,3)}
print("At theta=2: g =",g.subs(at2),"; J04/p4 =",s.cancel(J[0,4]/p4).subs(at2))
print("Integer mass vector with common denominator:")
pp = [v.subs(at2) for v in p]
D = s.ilcm(*(v.q for v in pp))
print([D*v for v in pp],"/",D)
```
