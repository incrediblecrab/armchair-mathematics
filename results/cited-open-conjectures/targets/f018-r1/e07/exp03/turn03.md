```python
from math import comb
from fractions import Fraction
from itertools import product
import numpy as np

def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# Extra powers (a,b,c,d,e,f) on (18,28,36,38,46,68).
# The weight exp(04)+exp(57) selects height words (5,5,"",5,"",56).
# T=7+a+b+d counts the main chains; C=4+c and E=5+e count
# copies eligible for (4,3,6) and (4,6); F=1+f counts (6,5).
# The height target is (1+s,2,5+s,9,T+F-3,4+F-s).
# First choose height 1 and 2, both compulsory inside the main chains.
def pref(a,b,s):
    return B(2+a,1+s)*B(4+a+b-1-s,1-s)

# In the residual coefficient k counts active 4's in C+E, g counts
# C copies marked 3, and t counts F copies NOT marked 5.
# Sum over choices of optional 6's by Vandermonde.
def residual(T,C,E,F,s):
    return sum(
        sum(B(7-k,3+s-g)*B(C,g)*B(C+E-g,k-g) for g in range(4+s))
        * sum(B(T-2,10-k-t)*B(10-k-t,7-k)*B(F,t)*B(k+t,4-s+t)
              for t in range(4))
        for k in range(8))

def row(p):
    a,b,c,d,e,f=p
    return tuple(pref(a,b,s)*residual(7+a+b+d,4+c,5+e,1+f,s)
                 for s in (-1,0,1))

# Independent ordinary height-dictionary computation at small powers.
supports=(("","5","45","345","2345","12345"),("","5","45","345","2345"),
          ("","4","34","46","346"),("","5","45","345"),("","4","46"),("","6","56"))
def direct(p):
    a,b,c,d,e,f=p
    zs=[(1+s,2,5+s,9,5+a+b+d+f,5+f-s) for s in (-1,0,1)]
    cap=tuple(map(max,zip(*zs)))
    shifts=lambda w: sum(1<<(6*(int(i)-1)) for i in w)
    pack=lambda v:sum(h<<(6*i) for i,h in enumerate(v))
    F={0:1}
    for words,n,m in zip(supports,p,(2,2,4,3,5,1)):
        ds=list(map(shifts,words))
        for _ in range(m+n):
            G={}
            for x,v in F.items():
                for h in ds:
                    y=x+h
                    G[y]=G.get(y,0)+v
            F={k:v for k,v in G.items() if all((k>>(6*i))%64<=c for i,c in enumerate(cap))}
    return tuple(F.get(pack(z),0) for z in zs)
for p in ((0,)*6,(1,0,1,0,2,1),(0,1,0,2,1,2),(2,1,1,1,0,0)):
    assert direct(p)==row(p)
    print("extra powers and direct triple",p,row(p))

# Certify all independent powers at once. The four variables below are
# (x,y,z,t)=(a+b+d,c,e,f). Each residual has coordinate degrees at
# most (10,7,7,3), by the displayed binomial formula.
ds=(20,14,14,6)
X,Y,Z,T=[list(range(n+1)) for n in ds]
def full_grid(s):
    out=np.zeros(tuple(n+1 for n in ds),dtype=object)
    for k in range(8):
        yz=np.array([[sum(B(7-k,3+s-g)*B(4+y,g)*B(9+y+z-g,k-g)
                          for g in range(4+s)) for z in Z] for y in Y],dtype=object)
        xt=np.array([[sum(B(5+x,10-k-t)*B(10-k-t,7-k)*B(1+v,t)*B(k+t,4-s+t)
                          for t in range(4)) for v in T] for x in X],dtype=object)
        out+=xt[:,None,None,:]*yz[None,:,:,None]
    return out
def differences_at_zero(V):
    V=V.copy()
    for ax in range(V.ndim):
        W=np.moveaxis(V,ax,0)
        data=W.copy()
        for i in range(len(W)):
            W[i]=data[0]
            data=data[1:]-data[:-1]
    return V
l,m,r=map(full_grid,(-1,0,1))
U,V=map(differences_at_zero,(m*m,l*r))
assert np.all(U>=0) and np.all(V>=0)
indices=np.argwhere(V>0)
ratio,where=min((Fraction(U[tuple(i)],V[tuple(i)]),tuple(map(int,i))) for i in indices)
# pref(0)^2 / (pref(-1)*pref(+1)) = 4*A*(A+B-1)/((A-1)*(A+B)) >= 4
# where A=2+a, B=2+b. So 4*ratio bounds every actual row ratio.
D=4*U-V
print("mixed Newton arrays: nonzero U,V,D; negative D:",
      *(np.count_nonzero(W) for W in (U,V,D)),np.count_nonzero(D<0))
print("sharp coefficientwise residual-ratio bound and multi-index:",ratio,where)
print("certified actual ratio lower bound:",4*ratio,
      "certificate attained in coefficient comparison:",U[where],V[where])
print("constant Newton coefficient of 4*Mres^2-Lres*Rres:",D[0,0,0,0])
for names,p in (("all N",lambda n:(n,)*6),("alternating",lambda n:(n,n*n,n,n*n,n,n*n))):
    print(names,[(n,Fraction(q[1]**2,q[0]*q[2])) for n in (1,10,100)
                 for q in [row(p(n))]])
```
