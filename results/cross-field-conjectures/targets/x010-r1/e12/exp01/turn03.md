```python
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm
import sympy as s

# Symbolically certify the endpoint constructions at the extremal rate b.
a,b,L,w,T,W,z,A = s.symbols("a b L w T W z A", positive=True)
k,t = (b-1)/(b-a),(1-a)/(b-a)
M,N = 1+b*A/(b-1),1-a*A/(1-a)
AL,AH = (1-a)*(1-w)/a,(b-1)*(L-1)/b
C = lambda lo,hi,m: (lo+hi-m)/(lo*hi)
def eq(x,y):
    assert s.factor(x-y) == 0

# The maximum's shared mass is a sum of nonnegative terms:
# L>=1, aL<=1, 1/b<=N<=W<=1.
Nh = N.subs(A,AH)
eq(1-k/L-t*C(1/b,W,Nh),
   k*(L-1)*(1/L-a)+t*b*(Nh-1/b)*(1/W-1))
eq(((1-a)*(b-1)-a*b*A).subs(A,AH), (b-1)*(1-a*L))

# The minimum's shared mass is nonnegative since bw>=1>=aT.
Ml = M.subs(A,AL)
eq(1-t/w-k*C(1,T,Ml),t*(1-w)*(b*w-a*T)/(a*T*w))
# With high hub at w, its cable to a low site z has weight p_z*c.
# Low-low weights are (a/w)(p_z*z)(p_y*y); their force divided by
# p_z is residual*(1,a). This also works at the shared site z=0.
c = (1-a*k*z)/w
residual = a*k*z*(z-Ml)/w
eq(c*(z-w)+residual,z-1)
eq(c*(a*z-b*w)+a*residual,b*(a*z-1))
print("General endpoint certificates: exact symbolic shared masses and low-site balances.")

def X(j,z):
    return (z-1,j*z-1)
def moments(X,p):
    return tuple(sum(m*x[i]**2 for x,m in zip(X,p)) for i in (0,1))
def check(X,p,J,r):
    assert len(set(X))==len(X) and sum(p)==1 and min(p)>0 and min(J.values())>=0
    for i,x in enumerate(X):
        for h,rate in enumerate((1,r)):
            f = sum(q*(x[h]-X[v if u==i else u][h]) for (u,v),q in J.items() if i in (u,v))
            assert f == p[i]*rate*x[h]
def candidate(a,b,L,w,g):
    k,t=(b-1)/(b-a),(1-a)/(b-a)
    lo,hi=(1-a)*(1-w)/a,(b-1)*(L-1)/b
    if not 0<lo<hi or not (L<1/a and w<1): return
    tri=[X(a,F(0)),X(a,L),X(b,w)]
    o=[1-k/L-t/w,k/L,t/w]
    if min(o)<=0: return
    lam=[F(j,sum(g)) for j in g]
    y=tuple(sum(h*x[i] for h,x in zip(lam,tri)) for i in (0,1))
    if y[1]<=0 or 1+y[0]>min(L,w): return
    uv=[u*v for u,v in tri]
    den=sum(h*q for h,q in zip(lam,uv))-y[0]*y[1]
    if not den: return
    p3=sum(h*q for h,q in zip(o,uv))/den
    p=[o[i]-p3*lam[i] for i in range(3)]+[p3]
    if min(p)<=0: return
    xx=tri+[y]
    A,B=moments(xx,p)
    def prod(i,j):
        return xx[i][0]*xx[j][0]/A,xx[i][1]*xx[j][1]
    f,c=prod(0,1)
    d,e=prod(2,3)
    det=(1+f)*e-(1+d)*c
    if not det: return
    q,vterm=(f*e-d*c)/det,(d-f)/det
    r=q-vterm*B
    if r<=1: return
    J={}
    for i,j in combinations(range(4),2):
        u,v=prod(i,j)
        h=p[i]*p[j]*(q+(q-1)*u+vterm*v)
        if (i,j) in [(0,1),(2,3)]:
            assert h==0
        else:
            if h<=0: return
            J[i,j]=h
    check(xx,p,J,r)
    return a,b,L,w,g,r,xx,p,J,A,B,lo,hi

best=None
count=0
for a,b,L,w in product(map(F,["1/3","1/2","2/3","3/4"]),
                       map(F,["2","3","4","5"]),
                       map(F,["5/4","4/3","3/2","5/3","7/4","2"]),
                       map(F,["1/2","2/3","3/4","4/5","5/6","7/8"])):
    for g in product(range(1,6),repeat=3):
        if gcd(*g)!=1: continue
        res=candidate(a,b,L,w,g)
        if res is None: continue
        count+=1
        r=res[5]
        score=(r.denominator,r.numerator,max(res[-4].denominator,res[-2].denominator),
               sum(g),a.denominator+b.denominator+L.denominator+w.denominator)
        if best is None or score<best[0]: best=(score,res)
assert best
a,b,L,w,g,r,xx,p,J,A,B,lo,hi=best[1]
k,t=(b-1)/(b-a),(1-a)/(b-a)
def raw(data):
    d=lcm(*(x.denominator for x in data))
    return [int(x*d) for x in data],d
def printable(xx):
    return [tuple(map(str,x)) for x in xx]
print("Positive cycles in nontrivial two-endpoint grid:",count)
print("Selected a,b,L,w =",*[str(e) for e in (a,b,L,w)],"barycentric weights",g)
print("rho",r,"sites",printable(xx),"masses",raw(p),"cycle edges",list(J),"cables",raw(J.values()))
z=xx[-1][0]+1
vL,vH=a*z-1,b*z-1
theta=(xx[-1][1]-vL)/(vH-vL)
q3=sum(j for e,j in J.items() if 3 in e)/p[3]
Bs=B+p[3]*(vH-xx[-1][1])*(xx[-1][1]-vL)
assert Bs==(1-a)*(b-1)-a*b*A and q3<=r
print("split A,B =",A,Bs,"theta",theta,"q3",q3,"sharp interval",lo,hi,
      "weight on upper endpoint",(A-lo)/(hi-lo))

def twopoint(total,lo,hi,mean):
    return [total*(hi-mean)/((hi-lo)*lo),total*(mean-lo)/((hi-lo)*hi)]
for lower,Astar in ((True,lo),(False,hi)):
    if lower:
        zlow=[F(0),F(1),L]
        xx=[X(a,z) for z in zlow]+[X(b,w)]
        m=twopoint(k,F(1),L,1+b*Astar/(b-1))
        pp=[1-t/w-sum(m),*m,t/w]
        jj={(i,j):a*pp[i]*pp[j]*zlow[i]*zlow[j]/w
            for i,j in combinations(range(3),2)}
        jj.update({(i,3):pp[i]*(1-a*k*zlow[i])/w for i in range(3)})
    else:
        xx=[X(a,F(0)),X(a,L),X(b,1/b),X(b,w)]
        m=twopoint(t,1/b,w,1-a*Astar/(1-a))
        pp=[1-k/L-sum(m),k/L,*m]
        Bstar=(b-1)*(1-a*L)
        jj={(i,j):pp[i]*pp[j]*(1-(b-1)*xx[i][1]*xx[j][1]/Bstar)
            for i,j in combinations(range(4),2)}
    # Remove any zero masses (the given kernels then have no incident cables).
    live=[i for i,h in enumerate(pp) if h]
    assert all(q==0 for (i,j),q in jj.items() if i not in live or j not in live)
    xx=[xx[i] for i in live]
    pp=[pp[i] for i in live]
    jj={(live.index(i),live.index(j)):q for (i,j),q in jj.items() if i in live and j in live}
    check(xx,pp,jj,b)
    assert all(x in [X(a,F(0)),X(a,L),X(b,w)] or 0 in x for x in xx)
    lam=(r-1)/(b-1)
    jr={e:lam*q+(1-lam)*pp[e[0]]*pp[e[1]] for e,q in jj.items()}
    check(xx,pp,jr,r)
    assert moments(xx,pp)==(Astar,(1-a)*(b-1)-a*b*Astar)
    print("min" if lower else "max","sites",printable(xx),"p",raw(pp),"edge order",list(jj),
          "J at b",raw(jj.values()),"reset interpolation coefficient",lam)
```
