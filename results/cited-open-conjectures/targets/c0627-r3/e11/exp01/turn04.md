```python
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np

@lru_cache(None)
def charcoef(c,i,j):
    if min(i,j)<0 or i+j>sum(c): return 0,0
    if sum(c)==0: return 1,0
    h=next(t for t,x in enumerate(c) if x)
    d=tuple(x-(t==h) for t,x in enumerate(c))
    def rot(z,k):
        a,b=z
        return ((a,b),(-b,a-b),(b-a,-a))[k%3]
    return tuple(map(sum,zip(charcoef(d,i,j),rot(charcoef(d,i-1,j),h),rot(charcoef(d,i,j-1),2*h))))

def equations(m):
    ts=[(0,0),(0,1),(1,0),(1,1),(1,2)]
    cs=[(m-i-j,i,j) for i in range(m+1) for j in range(m-i+1)]
    cols=[(h,t,c) for h,t in enumerate(ts) for c in cs
          if h or (c[1]<=c[2] and c[0]!=m)]
    eq=[]; ann=[]; selfneg=[]
    for b in product(range(3),repeat=3):
        neg=tuple(-x%3 for x in b)
        for _,i,j in cs:
            if (sum(b)+i+2*j)%3 or (b,i,j)>(neg,j,i): continue
            wt=sum(x!=0 for x in b)+i+j
            if not wt: continue
            bad=(wt<=3 or (2 not in b and sum(b)+i+2*j==21)
                 or (2 not in neg and sum(neg)+j+2*i==21))
            row=[]
            for h,t,c in cols:
                A,B=charcoef(c,i,j)
                row.append((2*A-B,-A-B,2*B-A)[(b[1]*t[0]+b[2]*t[1])%3])
            eq.append(row+[-comb(m,i)*comb(m-i,j)])
            ann.append(bad)
            selfneg.append(b==neg and i==j)
    G=np.array([h for h,t,c in cols])
    return np.array(eq,dtype=np.int64),np.array(ann),np.array(selfneg),np.array([G==h for h in range(5)],int)

# Exact elimination over Z/p^e. A failure is an inconsistent necessary
# congruence, not a floating-point integer-programming status.
def local_solve(A,p,e):
    modulus=p**e
    A=A%modulus
    pivots=[0]*e
    for level in range(e):
        while len(A) and A.shape[1]>1:
            units=(A[:,:-1]%p!=0)
            if not units.any(): break
            i,j=map(int,np.unravel_index(units.argmax(),units.shape))
            A[[0,i]]=A[[i,0]]
            A[:,[0,j]]=A[:,[j,0]]
            pivot=(A[0,1:]*pow(int(A[0,0]),-1,modulus))%modulus
            A=(A[1:,1:]-A[1:,0,None]*pivot)%modulus
            pivots[level]+=1
        if np.any(A[:,-1]%p):
            return False,level+1,pivots
        A//=p
        modulus//=p
    return True,e,pivots

for m,a in [(15,6),(16,7)]:
    A,F,S,E=equations(m)
    n=3**(a-2)
    L=np.c_[E,[(n-1)//2,n,n,n,n]]
    for p,e,depth in [(3,15,a),(2,15,1),(5,8,0),(7,7,0)]:
        Q=p**e
        A0=np.vstack((L,A[F]))
        use=(~F if p==3 else (~F&S) if p==2 else np.zeros(len(F),bool))
        if use.any():
            A0=np.vstack((A0,((A[use]%(p**depth))*(Q//p**depth))%Q))
        ok,lev,ranks=local_solve(A0,p,e)
        print("m,a",m,a,"prime",p,"consistent",ok,"levels",lev,"pivot counts",ranks,flush=True)
```
