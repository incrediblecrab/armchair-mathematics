```python
from math import gcd
from functools import reduce
from itertools import product
from fractions import Fraction
import numpy as np

# Compute the ENTIRE invariant nef slice a=1, not only its lattice
# points through a=60. Work in homogeneous coordinates (a,b,c,e,u,v,s,t).
def primitive(row):
    row = tuple(map(int,row))
    g = reduce(gcd,row,0)
    return tuple(i//g for i in row) if g else row

def nef_rows(n):
    a,b,c,e,u,v,s,t,y,z = np.eye(10,dtype=np.int64)
    rows = [u,v,s,t,b-u-n*s,b-v-n*s,c-v-t,c-n*t,e-2*s,e-s-t,
            a-3*b+2*u,a-2*b-n*c+(n+1)*v,a-b-2*n*e+2*n*s,
            a-2*c-2*n*e+(2*n+1)*t,b-2*u,b-u-v]
    groups = [
        [2*y+2*z-a,a-2*y-2*z,y-u,z-v,2*y-n*s,y+z-n*s,2*z-n*t,
         2*y-b,y+z-b,(n+1)*z-n*c,2*y+z-n*e,y+2*z-n*e],
        [y-n*s,z-n*s,a-y-2*z-u,a-2*z-b,a-y-z-b,y+z-n*e,2*z-n*e],
        [y-n*s,z-n*t,a-2*y-z-v,a-y-z-b,
         n*a-2*n*y-(n-1)*z-n*c,z-c,2*y-n*e,y+z-n*e]]
    for group in groups:
        for j in (8,9):
            pos=[r for r in group if r[j]>0]
            neg=[r for r in group if r[j]<0]
            group=[r for r in group if r[j]==0]+[
                (-q[j])*p+p[j]*q for p in pos for q in neg]
            group=[np.array(r,dtype=np.int64) for r in set(map(primitive,group)) if any(r)]
        rows.extend(group)
    return list(dict.fromkeys(primitive(r[:8]) for r in rows if any(r)))

def dot(x,y): return sum(a*b for a,b in zip(x,y))

def vertices(n):
    # Begin with the simplex x_i>=0, sum x_i<=7a. Every feasible
    # height is <=a, by the rank-difference-two and special-plane bounds.
    V=[(1,)+(0,)*7]+[(1,)+tuple(7*int(j==i) for j in range(7)) for i in range(7)]
    active=[127]+[(127^(1<<j))|128 for j in range(7)]
    cuts=nef_rows(n)
    bit=128
    for R in cuts:
        ds=[dot(R,p) for p in V]
        if min(ds)>=0: continue
        bit <<= 1
        P=[i for i,d in enumerate(ds) if d>0]
        M=[i for i,d in enumerate(ds) if d<0]
        keep=[i for i,d in enumerate(ds) if d>=0]
        W=[V[i] for i in keep]
        ac=[active[i]|(bit if ds[i]==0 else 0) for i in keep]
        # An edge is precisely a pair of vertices for which no third
        # vertex contains their common tight facets. All arithmetic exact.
        faces={}
        for i,mask in enumerate(active):
            while mask:
                f=mask&-mask
                faces[f]=faces.get(f,0)|(1<<i)
                mask-=f
        for i,j in product(P,M):
            mask=active[i]&active[j]
            if mask.bit_count()<6: continue
            idx=(1<<i)|(1<<j)
            possible=(1<<len(V))-1
            rest=mask
            while rest and possible!=idx:
                f=rest&-rest
                possible &= faces[f]
                rest-=f
            if possible!=idx: continue
            W.append(primitive(tuple(ds[i]*q-ds[j]*p for p,q in zip(V[i],V[j]))))
            ac.append(mask|bit)
        V,active=W,ac
    assert len(V)==len(set(V)) and all(dot(r,p)>=0 for r in cuts for p in V)
    return V

def volume(n,p):
    a,b,c,e,u,v,s,t=p
    rows=((2,u,3,3*b),(2,v,n+2,2*b+n*c),
          (5*n*n,s,2*n+1,b+2*n*e),(n*n,t,2*n+2,2*c+2*n*e))
    return a**3-5*b**3-2*n*c**3-4*n**3*e**3+sum(
        m*w*w*(3*(B-a)-2*(k-1)*w) for m,w,k,B in rows)

# By the matroid Hodge index inequality, volume^(1/3) is concave
# on the nef slice; hence a least-volume vertex is a global minimizer.
# A bound >=1/10 would imply 6*(-chi)>=D^3-6a^2+11a-6>0 for a>=60.
for n in (3,4,5,6,8,12,20,60,100):
    V=vertices(n)
    p=min(V,key=lambda p: Fraction(volume(n,p),p[0]**3))
    print("n",n,"vertex count",len(V),"minimum D^3/a^3",
          Fraction(volume(n,p),p[0]**3),"primitive minimizer",p,flush=True)
```
