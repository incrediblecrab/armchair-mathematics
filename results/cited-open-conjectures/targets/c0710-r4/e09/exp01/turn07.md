```python
from fractions import Fraction
from functools import lru_cache
from sympy import ZZ
from sympy.polys.rings import ring

p = 11
R, x = ring("x", ZZ)
rows = [(120,40,10,28,16), (156,52,13,40,16), (520,130,78,90,12)]

def division11(B,H):
    a,b = -B-H,B*H
    f = x*(x-B)*(x-H)
    v = x**6+2*a*x**5+5*b*x**4-5*b*b*x**2-2*a*b*b*x-b**3
    @lru_cache(None)
    def eta(n):
        # psi_n for odd n, psi_n/(2y) for even n.
        if n <= 4:
            return (R.zero,R.one,R.one,3*x**4+4*a*x**3+6*b*x*x-b*b,2*v)[n]
        k = n//2
        if n%2 == 0:
            return eta(k)*(eta(k+2)*eta(k-1)**2-eta(k-2)*eta(k+1)**2)
        A,D = eta(k+2)*eta(k)**3,eta(k-1)*eta(k+1)**3
        return A-16*f*f*D if k%2 else 16*f*f*A-D
    d = eta(11)
    F = x*d*d-4*f*eta(12)*eta(10)
    assert d.degree()==60 and d[(60,)]==11
    assert F.degree()==121 and F[(121,)]==1 and F.get((120,),0)==0
    return F.get((119,),0),d.get((59,),0)

# In reciprocal coordinates z=Z/X this certifies
# F_11(1,z)=1+O(z²), G_11(1,z)=z*(11+O(z))² over Z.
# Iterating on z in 11² Z_11 therefore increases its valuation by 2.
for _,_,B,H,_ in rows:
    print("formal [11], B,H, coefficient of z² in F, coefficient of z in sqrt(G/z):",
          B,H,*division11(B,H))

N = p**3
def red(f,n=N):
    return R.from_dict({k:int(c)%n for k,c in f.items() if c%n})
def two(X,Z,B,H):
    return red((X*X-B*H*Z*Z)**2),red(4*X*Z*(X-B*Z)*(X-H*Z))
def three(X,Z,B,H):
    a,b=-B-H,B*H
    d=3*X**4+4*a*X**3*Z+6*b*X**2*Z**2-b*b*Z**4
    v=X**6+2*a*X**5*Z+5*b*X**4*Z**2-5*b*b*X**2*Z**4-2*a*b*b*X*Z**5-b**3*Z**6
    return red(X*d*d-8*X*(X-B*Z)*(X-H*Z)*v),red(Z*d*d)

def invariant_polys(row,t):
    K,C,B,H,m=row
    X,Z=red(C+K*t),R.one
    for op in ([two]*4 if m==16 else [two,two,three]):
        X,Z=op(X,Z,B,H)
    x0=int(X.get((0,),0))%p
    assert x0 and red(X,p)==R(x0)
    assert all(c%(p*p)==0 for c in Z.values())
    # These are polynomial congruences in the free disk variable, not
    # value tables. L=local homogeneous height/p; W=elliptic log²/p².
    L=red(X**(p-1)-1,p*p)
    assert all(c%p==0 for c in L.values())
    L=red(L.quo_ground(p)*pow((p-1)*m*m,-1,p),p)
    W=red(Z.quo_ground(p*p)*pow(x0*m*m,-1,p),p)
    return L,W

def flog(n):
    return (pow(n,p-1,p*p)-1)//p*pow(p-1,-1,p)%p
def modfrac(q):
    q=Fraction(q)
    return q.numerator*pow(q.denominator,-1,p)%p

c0=[(Fraction(3,2),Fraction(3,4),Fraction(1,2),0,0),
    (Fraction(3,2),Fraction(5,6),0,0,Fraction(1,2))]
base=[invariant_polys(row,R.zero) for row in rows]
L0=[int(L.get((0,),0)) for L,W in base]
W0=[int(W.get((0,),0)) for L,W in base]
h=[(L0[j]-sum(modfrac(c)*flog(l) for c,l in zip(c0[j],(2,3,5,7,13))))%p
   for j in (0,1)]
print("base L,W; global h/p for the first two:",L0,W0,h)

for name,t in (("constant",p*x),("branch10",(p*p*x*x-1)*pow(10,-1,N))):
    lw=[invariant_polys(row,t) for row in rows]
    e=[L-L0[j]-h[j]*(W*pow(W0[j],-1,p)-1)
       for j,(L,W) in enumerate(lw[:2])]
    D=red(e[1]-e[0],p)
    print(name,"(L,W) polynomial reductions:",[(str(L),str(W)) for L,W in lw])
    print("QC difference D; independent rank-one condition W_last:",str(D),str(lw[2][1]))
    if name=="constant":
        assert D==7*x+10*x*x and lw[2][1]==3*x*x
        print("D(0)=0 exactly by normalization; D'(0) mod 11 =",D[(1,)])
    else:
        assert D==R(9)
```
