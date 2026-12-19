```python
import sympy as S

r,s,t,z,y,A = S.symbols("r s t z y A", real=True)
a,b,m = S.symbols("a b m", positive=True)
Q = S.Rational

def zero(x):
    assert S.factor(S.cancel(x)) == 0, x

def fg(k,z,r):
    if k == 1:
        return ((3-r)*z+2*r-3)/2, ((1-r)*z+2*r-1)/2
    return ((3*r-1)*z+1-2*r)/2, (3*(r-1)*z+3-2*r)/2

def D(k,z,y,r):
    f,g = fg(k,z,r)
    return S.expand(2*(y*f-z*g))

def X(k,z):
    return S.Matrix([z-1,k*z-2])

# Correct the multiplicity at s=0 in the previous resultant check.
res = S.factor(S.resultant(D(1,s,t,r),D(3,t,s,r),t))
zero(res + 4*r*(r-1)*s**2*(s-2)*(s-1))
for ss,tt in [(0,0),(1,1),(2,Q(2,3))]:
    zero(D(1,ss,tt,r))
    zero(D(3,tt,ss,r))
for k,j in [(1,3),(3,1)]:
    K = S.Matrix.hstack(X(k,z)-X(j,y),S.diag(1,r)*X(k,z)).det()
    zero(K-(1 if k==1 else -1)*D(k,z,y,r))
    zero(S.diff(D(k,z,y,r)/(2*y),y)-z*fg(k,z,r)[1]/y**2)
print("simultaneous-cut resultant:",res)
print("at positive simultaneous roots:",
      S.factor(D(1,1,t,r)),S.factor(D(1,2,t,r)))

def chord(a,b,m):
    return (a+b-m)/(a*b)

zero(chord(a,b,m)-1/m-(m-a)*(b-m)/(a*b*m))
zero(chord(1,2,1+3*A)+chord(Q(2,3),1,1-A)-2)

# A singleton opposite hub fixes both the mean and the reciprocal mean.
# Cutting to a root preserves the secant inequality when the unchanged
# endpoint has the indicated residual sign.
for k,mean in [(1,4-3*y),(3,(4-y)/3)]:
    poly = S.Poly(D(k,z,y,r),z)
    aa,bb,dd = poly.all_coeffs()
    zero(aa*mean+bb+dd*(2-1/y))
    zero(dd*(chord(a,b,mean)-(2-1/y)) -
         (b-mean)*poly.eval(a)/(a*(b-a)) -
         (mean-a)*poly.eval(b)/(b*(b-a)))
    axes = (1,2) if k == 1 else (Q(2,3),1)
    print("singleton rail",k,"constant",S.factor(dd),
          "axis residuals",[S.factor(poly.eval(x)) for x in axes])

# For two occupied endpoints on each rail, the increasing coupling of
# stJ leaves a diagonal-only end on EACH rail. Its tangential sign is
# exactly one of the four invariant-corner inequalities.
u,v,w = S.symbols("u v w", nonnegative=True)
for G,lowrow,lowcol in [
    (S.Matrix([[u,0],[v,w]]),u,u+v),
    (S.Matrix([[u,v],[0,w]]),u+v,u)]:
    zero(sum(G.row(0))-lowrow)
    zero(sum(G.col(0))-lowcol)
    zero(sum(G)-(u+v+w))
    assert G[0,1]*G[1,0] == 0

def verify(rail_sites,p,J,rr,A):
    sites = [X(k,z) for k,z in rail_sites]
    assert all(S.simplify(v)>0 for v in [*p,*J.values()])
    zero(sum(p)-1)
    for i,x in enumerate(sites):
        load = -p[i]*S.diag(1,rr)*x
        for (j,h),v in J.items():
            if i == j: load += v*(x-sites[h])
            if i == h: load += v*(x-sites[j])
        for e in load: zero(e)
    for j,moment in enumerate((A,1-3*A)):
        zero(sum(v*x[j]**2 for v,x in zip(p,sites))-moment)

rr = S.Integer(4)
H = Q(102,95)
sites = [(1,Q(5,9)),(1,Q(6,5)),(3,Q(2,3)),(3,H)]
p = list(map(Q,["324/6119","28795/73428","1440/6119","23465/73428"]))
js = {(0,2):Q(1296,6119),(1,3):Q(547105,881136),(2,3):Q(44460,177451)}
verify(sites,p,js,rr,Q(57,1055))
den = S.ilcm(*(vv.q for vv in [*p,*js.values()]))
print("r=4 normalization",den,"raw p",[den*a for a in p],
      "raw cables 13,24,34",[den*a for a in js.values()])
print("extremal cuts",*[S.factor(D(1,z,yy,rr)) for yy in (Q(2,3),H)])
print("reciprocal bound",S.factor(chord(Q(5,9),Q(6,5),1+3*A)+
                                  chord(Q(2,3),H,1-A)-2))

# An irrational singleton trim skipped by the rational batch:
# E=(3/2,2,2/3,2), rho=8. The lower endpoint follows from m1>=3/2;
# the upper endpoint is the horizontal axis component.
rr,c,L,H = S.Integer(8),Q(3,2),Q(2,3),Q(2)
q = (95+S.sqrt(1465))/84
assert 1<q<H
zero(D(3,q,c,rr))
assert D(3,H,c,rr)<0 and D(3,L,c,rr)<0
assert S.simplify(chord(L,q,Q(5,6))-(2-1/c))>0
zs = [L,Q(1),q]
sites = [(1,c)]+[(3,h) for h in zs]
pc = 1/(2*c)
popp = S.Matrix([[h**j for h in zs] for j in range(3)]).inv()*S.Matrix(
    [1-pc,Q(1,2),Q(5,12)])
p = [pc]+[S.factor(S.radsimp(v)) for v in popp]
js = {(0,i):S.factor(p[i]*fg(3,h,rr)[1]/c) for i,h in enumerate(zs,1)}
js[1,2] = S.factor(-p[1]*D(3,L,c,rr)/(2*c*(1-L)))
verify(sites,p,js,rr,Q(1,6))
verify([(1,Q(2)),(3,Q(2,3))],[Q(1,4),Q(3,4)],{(0,1):Q(3,16)},rr,Q(1,3))
print("r=8 exact face interval [1/6,1/3]; lower endpoint sites",sites,
      "masses",p,"cables",js)
```
