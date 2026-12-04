```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
from math import comb
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def split(k):
    return [(i,j,k-i-j) for i in range(k+1) for j in range(k-i+1)]

def swap(t):
    return tuple(t[3*i+j] for j in range(3) for i in range(3))

# Pair orbit of actual cube points X,Y: (weight X, weight Y, |X intersect Y|).
# A pair of disjoint-pattern-family members can both hit these points, one
# at X and the other at Y. Count exactly by the three-variable enumerator.
def pointpairs(t):
    A=np.ones((1,1,1), dtype=np.int64)
    for i,j in product(range(3),repeat=2):
        steps=[(a,b,a*b) for a,b in product((0,1),repeat=2)
               if (i==2 or a==1-i) and (j==2 or b==1-j)]
        for _ in range(t[3*i+j]):
            s=A.shape
            B=np.zeros(tuple(x+max(d[k] for d in steps) for k,x in enumerate(s)),np.int64)
            for x,y,z in steps:B[x:x+s[0],y:y+s[1],z:z+s[2]]+=A
            A=B
    return A

class Model:
    def __init__(self,n,active):
        self.n=n; self.active=active
        self.O=[]; self.Z=[]
        ks=[(a,b,h) for b in range(n+1) for a in range(b+1)
            for h in range(max(0,a+b-n),a+1)]
        den=np.array([C(n,a)*C(a,h)*C(n-a,b-h) for a,b,h in ks],dtype=np.float64)
        self.ks=ks
        for r,c in product(active,repeat=2):
            s=(r,7-r,n-7)
            for p in split(c):
                for q in split(7-c):
                    f=tuple(k-i-j for k,i,j in zip(s,p,q))
                    if min(f)<0:continue
                    t=tuple(z for row in zip(p,q,f) for z in row)
                    dia=not any(t[i] for i in (1,2,3,5,6,7))
                    if not(t[1]+t[3] or dia):continue
                    key=(r,c,t); rev=(c,r,swap(t))
                    if key>rev:continue
                    orb=[key] if key==rev else [key,rev]
                    self.O.append(orb)
                    A=pointpairs(t); w=np.zeros((n+1,n+1,n+1),np.int64)
                    a,b,h=A.shape; w[:a,:b,:h]=A
                    if len(orb)==2:w=w+w.transpose(1,0,2)
                    self.Z.append([w[a,b,h] for a,b,h in ks])
        self.Z=np.array(self.Z,dtype=float).T/den[:,None]
        self.L=[];self.lr=[]
        for r in active:
            for a,b,h in product(range(r+1),range(8-r),range(n-6)):
                d=C(r,a)*C(7-r,b)*C(n-7,h)
                row=[sum(C(t[2],a-t[0])*C(t[5],b-t[3])*C(t[8],h-t[6])
                         for i,j,t in o if i==r) for o in self.O]
                if max(row):self.L.append(np.array(row)/d);self.lr.append(r)
        self.L=np.array(self.L)
        self.F=[]; self.ft=[]
        for r,c in product(active,repeat=2):
            if r>c:continue
            self.F.append([sum(i==r and j==c for i,j,t in o) for o in self.O])
            self.ft.append((r,c))
            if r==c:
                self.F.append([int(i==r and j==r and not any(t[k] for k in (1,2,3,5,6,7)))
                               for ((i,j,t),*_) in self.O])
                self.ft.append((r,-1))

    def solve(self,M,triangles=True):
        n=self.n; N=len(self.O); ks=self.ks
        m=[sum(M[r]*C(n-7,a-r)/C(n,a) for r in self.active) for a in range(n+1)]
        f=[M[r]*(1 if c==-1 else M[c]) for r,c in self.ft]
        # At every pair of point-layers the probability both are uncovered
        # must be nonnegative; both mixed hit/miss probabilities must be too.
        upper=np.array([min(m[a],m[b]) for a,b,h in ks])
        lower=np.array([max(0,m[a]+m[b]-1) for a,b,h in ks])
        lr=np.array([M[r] for r in self.lr])
        tri=[]
        if triangles:
            # Three distinct points, starting and ending at distance <=10,
            # middle point obtained by flipping one bit of the starting point.
            # Hit(X)Hit(Y)+Hit(Y)Hit(Z)-Hit(X)Hit(Z) <= Hit(Y) pointwise.
            ix={k:i for i,k in enumerate(ks)}
            def idx(a,b,h):return ix[min(a,b),max(a,b),h]
            for a,b,h in ks:
                if a+b-2*h>10:continue
                for aa,hh,count in [(a+1,h+1,b-h),(a+1,h,n-a-b+h),
                                    (a-1,h-1,h),(a-1,h,a-h)]:
                    if not count:continue
                    ids=(idx(a,aa,min(a,aa)),idx(aa,b,hh),idx(a,b,h))
                    for i,j,k,center in [(0,1,2,aa),(0,2,1,a),(1,2,0,b)]:
                        tri.append((ids[i],ids[j],ids[k],center))
        T=np.array(tri,dtype=int).reshape(-1,4)
        rhs=np.array(m)[T[:,3]]
        rows=[];bs=[]; seen=set()
        for it in range(150):
            lp=linprog(np.zeros(N),A_eq=self.F,b_eq=f,A_ub=np.array(rows) if rows else None,
                       b_ub=bs or None,bounds=(0,None),method="highs")
            if not lp.success:return lp.status,it,len(rows)
            x=lp.x; z=self.Z@x
            viol=[self.L@x-lr,z-upper,lower-z,z[T[:,0]]+z[T[:,1]]-z[T[:,2]]-rhs]
            added=0
            for typ,V in enumerate(viol):
                for j in np.argsort(V)[-12:][::-1]:
                    if V[j]<2e-8:break
                    if (typ,j) in seen:continue
                    seen.add((typ,j))
                    if typ==0: row,k=self.L[j],lr[j]
                    elif typ==1: row,k=self.Z[j],upper[j]
                    elif typ==2: row,k=-self.Z[j],-lower[j]
                    else:
                        a,b,c,_=T[j];row,k=self.Z[a]+self.Z[b]-self.Z[c],rhs[j]
                    s=max(1e-10,max(abs(row)))
                    rows.append(row/s);bs.append(k/s);added+=1
            if not added:return 0,it,len(rows)
        return "cap",it,len(rows)

for n in (33,29,25,22):
    model=Model(n,(0,1,2,3))
    for M in [(0,0,32,53),(0,0,40,37),(0,0,46,25),(0,3,30,48),
              (0,7,18,60),(0,12,3,75),(1,0,31,51),(1,4,23,55),(1,7,15,62)]:
        print(n,M,model.solve(M),flush=True)
```
