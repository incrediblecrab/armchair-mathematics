```python
from functools import cache
from math import comb, prod
import numpy as np
from sympy import ZZ
from sympy.polys.rings import ring

R, q, X, Y = ring("q,X,Y", ZZ)  # X=q^a, Y=q^b
one, zero = R.one, R.zero

@cache
def G(n,k):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return G(n-1,k-1) + q**k * G(n-1,k)

types = [(h,i,r-h-i) for r in range(6)
         for h in range(min(r,2)+1) for i in range(r-h+1)]
F = {}
for T in types:
    h,i,j = T
    f = [one if sum(T)==0 else zero, zero, zero]
    for (d,u,v),fu in F.items():
        g = sum(T)-d-u-v
        if d>h or u>i or v>j or g<=0:
            continue
        w = (-1)**(g+1)*G(h,d)*G(i,u)*G(j,v)*q**((h-d)*(u+v))
        for k in range(3):
            f[k] += w*sum(fu[max(0,k-g):k+1], zero)
    F[T] = f

# E clears both Gaussian denominators, even when a or b is below 5.
# In that case the corresponding falling product vanishes when needed.
E = q**10 * prod((q**s-1 for s in range(1,6)), start=one)
gam = [zero]*3
for (d,u,v),fu in F.items():
    g = 6-d-u-v
    c = [(-1)**(g+1)*sum(fu[max(0,k-g+1):k+1],zero) for k in range(3)]
    A = c[0]
    B = c[1]-5*A
    C = c[2]-10*A-3*B
    w = (G(2,d)*q**((2-d)*(u+v)+10-comb(u,2)-comb(v,2))*G(u+v,u)
         * prod((q**s-1 for s in range(u+v+1,6)),start=one)
         * prod((X-q**s for s in range(u)),start=one)
         * prod((Y-q**s for s in range(v)),start=one))
    for k,t in enumerate((A,B,C)):
        gam[k] += w*t

def ev(p,Q,x,y):
    return sum(int(c)*Q**k*x**i*y**j for (k,i,j),c in p.items())

assert [ev(p,2,4,4) for p in gam] == [ev(E,2,4,4)*n for n in (2048,24712,25614)]
D = gam[1]**2-4*gam[0]*gam[2]  # E^2 times the actual discriminant
terms = [(k,i+j,j,int(c)) for (k,i,j),c in D.items()]
print("E^2 Delta: terms, degrees in q and (X,Y) jointly:",
      len(terms),max(k for k,m,n,c in terms),max(m for k,m,n,c in terms),flush=True)

# Write a=A or a>=A, and b-a=K or b-a>=K.
# In a free direction replace q^(a-A) or q^(b-a-K) by 1+s or 1+t.
# After q=2+z the whole cone is certified if every coefficient is
# nonnegative and the constant is positive.
@cache
def cert(A,K,free_a,free_gap):
    L = max(k+A*m+K*n for k,m,n,c in terms)
    raw = np.zeros((11 if free_a else 1,11 if free_gap else 1,L+1),dtype=object)
    for k,m,n,c in terms:
        raw[m if free_a else 0,n if free_gap else 0,k+A*m+K*n] += c
    for axis,shift in ((0,1),(1,1),(2,2)):
        t = np.moveaxis(raw,axis,0)
        deg = len(t)-1
        for ell in reversed(range(deg)):
            t[ell:deg] += shift*t[ell+1:deg+1]
    return (bool(raw[0,0,0]>0 and np.all(raw>=0)),
            int(np.count_nonzero(raw)),int(raw.min()),int(raw[0,0,0]))

def cover(A,free_a):
    for K in range(13):
        ok,n,low,c = cert(A,K,free_a,True)
        if ok:
            print("CERT a",">=" if free_a else "=",A,
                  "; gap fixed 0..",K-1,"and gap >=",K,
                  "; tail nonzero coefficients / constant:",n,c,flush=True)
            return True
        if not cert(A,K,free_a,False)[0]:
            print("uncertified at a",">=" if free_a else "=",A,
                  "and fixed gap",K,flush=True)
            return False
    print("uncertified tail at a",">=" if free_a else "=",A,flush=True)
    return False

fixed_ok = True
for A in range(2,11):
    if cover(A,True):
        print("Entire family certified:",fixed_ok,flush=True)
        break
    fixed_ok = cover(A,False) and fixed_ok
```
