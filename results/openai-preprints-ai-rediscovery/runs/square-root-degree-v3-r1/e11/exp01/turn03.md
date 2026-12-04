```python
from math import comb
from itertools import product
import numpy as np

# Every indicator on n=d+1 of degree <=d pairs its accepted vertices
# (one even, one odd). A pair of layer weights k<l has homogeneous form
# X^k Y^(n-l) (X^(l-k)+Y^(l-k))/(X+Y) after degree reduction.
# Thus for any fixed inner gate with nonnegative +/- Bernstein coefficients,
# testing all odd gaps suffices for ALL outer truth tables of this type.

def gate_profiles():
    profiles=set()
    for n in range(1,5):
        N=1<<n
        masks=np.arange(N)
        wt=np.array([i.bit_count() for i in range(N)])
        W=np.array([[(-1)**((i&j).bit_count()) for j in masks.tolist()]
                    for i in masks.tolist()],dtype=np.int32)
        for start in range(0,1<<N,4096):
            tt=(np.arange(start,min(1<<N,start+4096))[:,None]>>masks)&1
            hat=tt@W
            ds=np.max((hat!=0)*wt,axis=1)
            hist=tt@np.array([wt==k for k in range(n+1)]).T.astype(int)
            for d,c in set(zip(ds.tolist(),map(tuple,hist.tolist()))):
                if not d: continue
                # Divide c(X,1) by (1+X)^(n-d).
                for _ in range(n-d):
                    t=[c[0]]
                    for v in c[1:-1]: t.append(v-t[-1])
                    assert t[-1]==c[-1]
                    c=t
                profiles.add((d,tuple(c)))
    return sorted(profiles)

def conv(x,y):
    return np.convolve(x,y)
def linpow(c,b,k):
    return np.array([comb(k,i)*b**i*c**(k-i) for i in range(k+1)],dtype=object)
def atten(d,c):
    # homogeneous X=(1+3U), Y=(3+U); normalization 4^d
    A=sum(v*conv(linpow(1,3,k),linpow(3,1,d-k)) for k,v in enumerate(c))
    return A,linpow(4,4,d)-A

profiles=gate_profiles()
print("distinct inner bias profiles by minimal assigned degree",
      [sum(d==i for d,c in profiles) for i in range(1,5)])
bad=[]; tests=0
for d,c in profiles:
    A,B=atten(d,c)
    assert min(min(A),min(B))>=0
    if tuple(A)>tuple(B): continue # output reversal preserves odd-gap tests
    A2,B2=conv(A,A),conv(B,B)
    R=np.array([1],dtype=object); Bodd=B.copy()
    # R_(r+2) = A² R_r + B^r (B-A)
    for r in range(1,20,2):
        R=conv(A2,R)+conv(Bodd,B-A)
        Bodd=conv(Bodd,B2)
        tests+=1
        if min(R)<0:
            j=next(i for i,v in enumerate(R) if v<0)
            bad.append((d,c,r+2,j,int(R[j])))
            break
print("exact odd-gap tests through gap 21:",tests,"hits:",len(bad))
print("first witnesses",bad[:3])
```
