```python
from fractions import Fraction as F
from itertools import combinations
from math import prod

# Three rank-one factors whose q=0 image has infinite order.
# (K,C,B,H; away-from-p correction exponents at 2,3,5,7,13)
M = [(120,40,10,28,(F(3,2),F(3,4),F(1,2),0,0)),
     (156,52,13,40,(F(3,2),F(5,6),0,0,F(1,2))),
     (520,130,78,90,(F(3,2),0,F(1,2),0,F(1,2)))]
bad=(2,3,5,7,13)

def two(x,z,B,H):
    return (x*x-B*H*z*z)**2,4*x*z*(x-B*z)*(x-H*z)
def three(x,z,B,H):
    a,b=-(B+H),B*H
    d=3*x**4+4*a*x**3*z+6*b*x*x*z*z-b*b*z**4
    v=x**6+2*a*x**5*z+5*b*x**4*z**2-5*b*b*x*x*z**4-2*a*b*b*x*z**5-b**3*z**6
    return x*d*d-8*x*(x-B*z)*(x-H*z)*v,z*d*d
def fr(x,p):
    x=F(x)
    return x.numerator*pow(x.denominator,-1,p)%p
def flog(u,p):
    # log_p(u)/p modulo p for a p-adic unit.
    return (pow(u,p-1,p*p)-1)//p*pow(p-1,-1,p)%p
def data(row,t,p,ms):
    K,C,B,H,_=row
    n=p**3
    x,z=(C+K*t)%n,1
    for m in ms:
        x,z=(two if m==2 else three)(x,z,B,H)
        x%=n; z%=n
    assert x%p and z%(p*p)==0,(p,t,row,ms,x,z)
    scale=pow(prod(ms)**2,-1,p)
    # z_m=Z_m/X_m; log_E(mP)^2=z_m+O(z_m^2).
    # In the formal Kummer height with zero linear coefficient the
    # local correction to log_p(X_m) is O(z_m^2).
    return flog(x,p)*scale%p,(z//(p*p))*pow(x,-1,p)*scale%p

for p in (11,19):
    orders=[1+sum(sum(y*y%p==x*(x-r[2])*(x-r[3])%p for y in range(p))
                  for x in range(p)) for r in M]
    mss=[]
    for n in orders:
        ms=[]
        for m in (2,3,5):
            while n%m==0: ms.append(m); n//=m
        # The order 20 case only needs the order of the specific
        # q=0 reduction. Use [5] via general division polynomials below
        # if a factor 5 is actually needed.
        mss.append(ms)
    print("prime",p,"orders",orders,"multipliers",mss)
    if any(5 in s for s in mss):
        print("order with factor 5; defer this prime")
        continue
    base=[data(r,0,p,ms) for r,ms in zip(M,mss)]
    h=[(L-sum(fr(c,p)*flog(l,p) for c,l in zip(row[-1],bad)))%p
       for (L,W),row in zip(base,M)]
    print("at constant: (local height / p, elliptic log squared / p²)",base,
          "global height / p",h)
    good=[i for i in range(len(M)) if base[i][1]]
    for disk in ("constant","branch10"):
        diffs=[]
        for u in range(p):
            t=p*u if disk=="constant" else (p*p*u*u-1)*pow(10,-1,p**3)%p**3
            vals=[data(r,t,p,ms) for r,ms in zip(M,mss)]
            eq=[(vals[i][0]-base[i][0]-h[i]*(vals[i][1]*pow(base[i][1],-1,p)-1))%p
                for i in good]
            diffs.append(tuple((v-eq[0])%p for v in eq[1:]))
        print("disk",disk,"factor indices",good,"height differences / p mod p",diffs,
              "surviving digits",[i for i,v in enumerate(diffs) if not any(v)])
```
