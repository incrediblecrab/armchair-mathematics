```python
from fractions import Fraction
from itertools import combinations
import sympy as S

# Check whether ONE rational Rayleigh trial realizes all three local
# certificates, without choosing its entries separately for each support.
a,b,z,x,y = S.symbols("a b z x y")
def invariants(G,w):
    n=sum(w)
    Q=G*S.diag(*w)
    q2=Q*Q
    h=(3*Q+n*S.eye(len(w)))*Q*S.ones(len(w),1)
    wh=S.diag(*w)*h
    return [n,q2.trace(),(q2*Q).trace(),(q2*q2).trace(),(wh.T*Q*h)[0],(wh.T*h)[0]]

def at(f,sub):
    return S.sympify(f).subs(sub)
def moment_change(base,change):
    # Gradient of N,P,T,U,r -> 4N²/9-P+(r³-T)²/(U-r⁴)
    # at (3,6,6,18,2); the Rayleigh quotient is r=u/v.
    dn,dp,dt,du4,du,dv=change
    dr=(du-2*dv)/base[-1]
    return S.factor(8*dn/3-dp-2*dt-du4+56*dr)

def multipart(labels):
    return S.Matrix([[int(i!=j) for j in labels] for i in labels])

# Split two of the three base parts according to adjacency to the new cell.
G=multipart([0,0,1,1,2])
nbr=S.Matrix([1,0,1,0,0])
G=G.row_join(nbr).col_join(nbr.T.row_join(S.zeros(1,1)))
vals=invariants(G,[a,1-a,b,1-b,1,z])
base=[S.factor(at(v,{z:0})) for v in vals]
dv=[S.factor(S.diff(v,z).subs(z,0)) for v in vals]
f1=moment_change(base,dv)
excess=S.factor(f1-(4-2*(a+b))/3)
assert S.expand(excess-(2-a-b)**2/3-(a-b)**2)==0
print("universal shifted trial: bad insertion gain",f1,"excess over 1/3 deficit",excess)

# Deletion changes of the polynomial invariants are divisible by x*y:
# if either endpoint has zero weight, all the weighted walks contributing
# to N,P,T,U,u,v are unchanged. Evaluate the residual factor at equality.
G=multipart([0,1,2,0,1])
w=[1-x,1-y,1,x,y]
before=invariants(G,w)
G[3,4]=G[4,3]=0
after=invariants(G,w)
base=[at(v,{x:0,y:0}) for v in before]
delta=[]
for l,r in zip(before,after):
    d=r-l
    assert S.expand(at(d,{x:0}))==0 and S.expand(at(d,{y:0}))==0
    delta.append(at(S.diff(d,x,y),{x:0,y:0}))
print("universal shifted trial: limiting (N,P,T,U,u,v) jumps / xy",delta,
      "moment margin jump / xy",moment_change(base,delta))
assert moment_change(base,delta)==S.Rational(2,3)

g=[1+z*x,1+z*y,1-z*(x+y)]
vals=invariants(multipart([0,1,2]),g)
base=[at(v,{z:0}) for v in vals]
assert all(S.expand(at(S.diff(v,z),{z:0}))==0 for v in vals)
quadratic=[at(S.diff(v,z,2),{z:0})/2 for v in vals]
print("universal shifted trial: pure imbalance quadratic margin / deficit",
      S.cancel(moment_change(base,quadratic)/(-quadratic[1])))
assert S.cancel(moment_change(base,quadratic)/(-quadratic[1]))==S.Rational(5,9)

# A short entirely rational certificate for the 218-vertex interior example.
A=S.Matrix([[int(4<=(i-j)%15<=11) for j in range(15)] for i in range(15)])
w=[51,10,1,1,10,50,11,1,1,10,50,10,1,1,10]
N=sum(w)
Q=A*S.diag(*w)
P,T,U=[(Q**k).trace() for k in (2,3,4)]
h0=(3*Q+N*S.eye(15))*Q*S.ones(15,1)
for k in range(1,101):
    h=h0.applyfunc(lambda q:S.floor(k*q/max(h0)+S.Rational(1,2)))
    wh=S.diag(*w)*h
    r=(wh.T*Q*h)[0]/(wh.T*h)[0]
    ell=r**3-T
    d=U-r**4
    if ell>0 and d>0:
        margin=S.Rational(4*N*N,9)-P+ell**2/d
        if margin>0:
            print("218-vertex witness: h =",list(h),"Rayleigh =",r)
            print("moment margin > integer",S.floor(margin),
                  "; exact margin at rounded-down rho bound 419/3:",
                  S.factor(S.Rational(4*N*N,9)-P+
                           (S.Rational(419,3)**3-T)**2/(U-S.Rational(419,3)**4)),
                  "; r > 419/3?",bool(r>S.Rational(419,3)))
            break
```
