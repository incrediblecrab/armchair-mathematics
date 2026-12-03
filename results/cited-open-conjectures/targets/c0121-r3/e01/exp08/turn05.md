```python
from math import comb, factorial
from fractions import Fraction
from functools import lru_cache
from collections import Counter

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def V(x):
    return Fraction(1,factorial(x)) if x >= 0 else Fraction(0)

@lru_cache(None)
def W(a,x):
    assert a >= 0
    return factorial(x+a)//factorial(x) if x >= 0 else 0

# G(X,Y,h;z,s,k) counts choices of z positions in X+shared and s in
# Y+shared, with k marks eligible wherever all applicable choices selected
# that position. Compute it from three independent block polynomials.
privateX = ((0,0,0),(1,0,0),(1,0,1))
privateY = ((0,0,0),(0,1,0),(0,1,1))
shared = ((0,0,0),(1,0,0),(0,1,0),(1,1,0),(1,1,1))
def mul(poly,terms):
    out = {}
    for (u,v,j),c in poly.items():
        for du,dv,dj in terms:
            p = (u+du,v+dv,j+dj)
            out[p] = out.get(p,0)+c
    return out

# Normalized kernel G/(X!Y!). Along each slice Y-X is constant.
# Every factor below is a univariate LC interval weight on an affine
# argument with j-coefficient 0,+1 or -1 (the paper's Lemma 3.5).
def kernel(X,Y,h,z,s,k):
    lam = s+z-h
    if lam >= 0:
        n = sum(C(lam,k-j)*C(h,j)*C(Y+h-j,s)*C(X+h-j,z)
                for j in range(min(k,h)+1))
        return "intersection", n*V(X)*V(Y)
    side = "marked-X"
    if Y+z<X:
        X,Y,z,s=Y,X,s,z
        side="marked-Y"
    b,delta=-lam,Y+z-X
    assert 0<=b<=h and delta>=0
    common=V(Y)*V(X+h-z)*W(h-z,Y+z-k)
    n=0
    for j in range(min(k,z,X)+1):
        u=X-j
        # The quotient is LC in u: pair its first b linear factors as
        # (u+l)/(u+l+delta); the remaining h-b linear factors are LC.
        weight=Fraction(W(h,u),W(b,u+delta))
        n+=V(s-k+j)*V(j)*V(z-j)*V(k-j)*weight
    return side,common*n

limit=6
checked=Counter()
triples=bad=0
best=None
hbase={(0,0,0):1}
for h in range(limit+1):
    xbase=hbase
    rows={}
    for X in range(limit+1):
        poly=xbase
        for Y in range(limit+1):
            rows[X,Y]=poly
            assert sum(poly.values())==3**(X+Y)*5**h
            for z in range(X+h+1):
                for s in range(Y+h+1):
                    for k in range(min(X+s,Y+z)+2):
                        side,n=kernel(X,Y,h,z,s,k)
                        assert n*factorial(X)*factorial(Y)==poly.get((z,s,k),0)
                        checked[side]+=1
            if X>=2 and Y>=2:
                xx,yy=X-1,Y-1
                for p,left in rows[X-2,Y-2].items():
                    mid,right=rows[xx,yy][p],poly[p]
                    n=mid**2*(xx+1)*(yy+1)
                    d=left*right*xx*yy
                    triples+=1
                    bad+=n<d
                    if best is None or n*best[1]<best[0]*d:
                        best=n,d,(xx,yy,h,p,(left,mid,right))
            poly=mul(poly,privateY)
        xbase=mul(xbase,privateX)
    hbase=mul(hbase,shared)
print("Direct block counts vs normalized kernels by chart:",dict(checked))
print("Normalized diagonal triples:",triples,"LC failures:",bad,
      "min ratio:",Fraction(best[0],best[1]),"at",best[2])

# Explain the observed t=2 extremum without a multivariate expansion:
# r=2n,s=0, Laurent (alpha_a,alpha_b,alpha_d,alpha_e,alpha_f)=(0,0,-2n,n-1,-2)
# forbids numerator d,f and leaves P=b(c+e), R=ac(1+e).
for n in (1,2,8,32,128):
    triple=tuple(C(2,L)*C(2*n,n+1-L) for L in range(3))
    ratio=Fraction(triple[1]**2,triple[0]*triple[2])
    assert ratio==4*Fraction(n+1,n)**2
    print("r,s,t =", (2*n,0,2), "first c exponent =", -n-1,
          "exact ratio =", ratio,"entries =",triple if n<=8 else "(binomial formula)")
```
