```python
from math import comb, gcd
from fractions import Fraction
import numpy as np

# Diagonal chart on antipodal representatives: fix bit 16 to 0, let y be
# bits 1..14, and set bit 15 to parity(y) on E, 1-parity(y) on O.
# Each restricted real polynomial of degree <=7 on 15 bits is uniquely
# a(y)+bit15*b(y), deg a<=7, deg b<=6. Odd lifting to 16 preserves the cap.
# Work with integer indicator values g on E (not their signs). An integer
# extension is equivalent to b having integer multilinear coefficients.
m=14
n=1<<m
full=n-1
ids=np.arange(n,dtype=np.int64)
wt=np.array([i.bit_count() for i in range(n)],dtype=np.int64)
small=wt<=6
sgn=1-2*(wt%2)
rng=np.random.default_rng(815)

def zeta(x,upper=False,inverse=False):
    a=x.copy()
    for i in range(m):
        v=a.reshape(-1,2,1<<i)
        dst,src=(0,1) if upper else (1,0)
        if inverse: v[:,dst]-=v[:,src]
        else: v[:,dst]+=v[:,src]
    return a

def fwht(x):
    a=x.copy()
    for i in range(m):
        v=a.reshape(-1,2,1<<i)
        u,w=v[:,0].copy(),v[:,1].copy()
        v[:,0],v[:,1]=u+w,u-w
    return a

def interpolate(g):
    # For |R|>=8 the monomial coefficient c_R of g satisfies
    # (-1)^(|R|+1) c_R = 2^(|R|-7) sum_{T subset R} 2^(6-|T|) b_T.
    # After removing the row and column powers, the matrix indexed by
    # U=R^c and T (both of size <=6) is D[U,T]=[U disjoint T].
    # D=Z diag((-1)^|S|) Z^tr, Z[U,S]=[S subset U]; det(D)=+-1.
    c=zeta(g,inverse=True)
    H=np.zeros(n,dtype=np.int64)
    H[small]=-sgn[small]*(c[full^ids[small]]<<wt[small])  # 128 times scaled RHS
    d=zeta(H,inverse=True)
    d[~small]=0
    q=sgn*zeta(d,upper=True)
    b8192=np.where(small,q<<wt,0)
    # O-E = (1-2 parity(y))*b(y).
    return b8192,8192*g+sgn*zeta(b8192)

def test(g):
    b,o=interpolate(g)
    # The same extension from the parity-transfer Walsh multiplier:
    # reflection is +1 through level 7, -1 above level 7.
    v=fwht(np.where(wt<=7,1,-1)*fwht(g))
    assert np.array_equal(2*o,v)
    assert np.gcd.reduce(b,initial=8192)==np.gcd.reduce(o,initial=8192)
    return 8192//int(np.gcd.reduce(b,initial=8192))

# Test on every orbit of individual monomials, uniformly random 0/1 data,
# and integer-extendible inputs with nonzero seventh-degree terms.
mon_den=[]
for k in range(15):
    s=(1<<k)-1
    mon_den.append(test(((ids&s)==s).astype(np.int64)))
for _ in range(8):
    g=rng.integers(0,2,n)
    assert test(g) in [1<<i for i in range(12)]
    a=rng.integers(-2,3,n)*(wt<=7)
    b=rng.integers(-2,3,n)*small
    g=zeta(a)+(wt%2)*zeta(b)
    bb,oo=interpolate(g)
    assert np.array_equal(bb,8192*b) and test(g)==1
    for shift in (0,1,3,7,10):
        test(g+(rng.integers(0,2,n)<<shift))

index_exp=sum(comb(14,t)*(13-2*t) for t in range(7))
print("extension denominators on individual monomials by degree:",mon_den)
print("integer extension lattice index = 2^",index_exp,sep="")
print("image modulo 2 is RM(7,14): dimension",sum(comb(14,t) for t in range(8)),
      "independent first-digit conditions",int(small.sum()))
impulse=(ids==0).astype(np.int64)
_,col=interpolate(impulse)
assert np.all(col%4==0)
print("column of 2048 U by chart Hamming distance:",
      [int(col[(1<<k)-1]//4) for k in range(15)])
print("all direct Walsh comparisons passed")
```
