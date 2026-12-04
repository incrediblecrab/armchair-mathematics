```python
from itertools import product
from math import comb, prod
from fractions import Fraction
import time
import numpy as np
import sympy as sp

# An exact local cut on the even-half extension: fix the eight coordinates
# outside an 8-face. On the face, u=(1+f)/2 has equal masses on the two
# parities (degree-8 coefficient zero). For each of the eight face coordinates
# i, sum_even u*x_i - sum_odd u*x_i is INDEPENDENT of the outside assignment:
# it is 256 times the Fourier coefficient on the other seven face coordinates.
# Test whether any single common vector of these differences can support the
# required objective and layer counts. Odd completions are relaxed separately
# on different faces; thus failure is conclusive, success is not a witness.
start = time.monotonic()
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
T = sp.Matrix([[sum((-1)**i*C(d,i)*C(16-d,j-i) for i in range(j+1))
                for d in (1,3,5,7)] for j in range(9)])
L = T*sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()*sp.diag(sp.Rational(1,32),1,1,1)
den = int(sp.ilcm(*(sp.denom(q) for q in L)))
rows = [[int(q*den) for q in row] for row in L.tolist()]
profiles = []
for k,n0,n1,n2 in product((85,86),range(2),range(17),range(121)):
    v = [k,2*n0-1,2*n1-16,2*n2-120]
    N = [n0,n1,n2]
    for j in range(3,9):
        z = den*C(16,j)+sum(a*b for a,b in zip(rows[j],v))
        if z%(2*den) or not 0 <= z <= 2*den*C(16,j): break
        N.append(z//(2*den))
    else: profiles.append((k,tuple(N)))
assert len(profiles)==64

# In addition to the singleton objective, use integer dual objectives adding
# lambda times the signed sum on layer h minus that on its antipode.
duals = [(5,0),(5,2),(5,4),(5,8),(5,16),(4,4),(6,4),(6,8),(7,4)]
req = np.array([[2048*k+2*lam*(2*N[h]-C(16,h)) for h,lam in duals]
                for k,N in profiles],dtype=np.int64)
target = next(i for i,(k,N) in enumerate(profiles) if (k,*N[:3])==(85,0,14,105))
def weight(q,h,lam):
    return 16-2*q + lam*(int(q==h)-int(q==16-h))

def half(p,par):
    grid=[s for s in product(*(range(a+1) for a in p)) if sum(s)%2==par]
    if len(grid)>18: return None
    w=np.array([prod(C(a,b) for a,b in zip(p,s)) for s in grid],dtype=np.int32)
    # First moments are per individual coordinate of a block, not block sums.
    V=np.array([[int(m)*(a-2*b)//a for a,b in zip(p,s)]
                for s,m in zip(grid,w)],dtype=np.int32)
    sig=np.column_stack((w,V))
    score=np.array([[int(m)*weight(j+sum(s),h,lam)
                     for h,lam in duals for j in range(5)]
                    for s,m in zip(grid,w)],dtype=np.int32)
    # DP keyed by (positive mass, positive first moments). For each key,
    # retain the exact support function separately in every dual direction.
    key=np.zeros((1,1+len(p)),dtype=np.int32)
    val=-score.sum(axis=0,dtype=np.int32)[None,:]
    for a,b in zip(sig,score):
        keys=np.concatenate((key,key+a))
        vals=np.concatenate((val,val+2*b))
        key,inv=np.unique(keys,axis=0,return_inverse=True)
        val=np.full((len(key),score.shape[1]),-100000,dtype=np.int32)
        np.maximum.at(val,inv.ravel(),vals)
    return key,val

def check(p):
    ev=half(p,0)
    od=half(p,1)
    if ev is None or od is None: return
    E,EV=ev; O,OV=od
    counts=np.bincount(E[:,0],minlength=129)*np.bincount(O[:,0],minlength=129)
    if sum(counts)>6500000:
        print(p,"signature-pair cap",sum(counts),flush=True)
        return
    # Each difference is in [-128,128], so base 257 encodes it injectively.
    digits=257**np.arange(len(p),dtype=np.int64)
    ec=E[:,1:].astype(np.int64)@digits
    oc=O[:,1:].astype(np.int64)@digits
    allkeys=[]; allbest=[]
    for c in np.flatnonzero(counts):
        I=np.flatnonzero(E[:,0]==c); J=np.flatnonzero(O[:,0]==c)
        keys=(ec[I,None]-oc[J][None,:]).ravel()
        u,inv=np.unique(keys,return_inverse=True)
        v=np.full((len(u),EV.shape[1]),-100000,dtype=np.int32)
        # Match odd completions only by necessary moments of the extension.
        for col in range(EV.shape[1]):
            z=(EV[I,col,None]+OV[J,col][None,:]).ravel()
            np.maximum.at(v[:,col],inv,z)
        allkeys.append(u); allbest.append(v)
    u,inv=np.unique(np.concatenate(allkeys),return_inverse=True)
    best=np.full((len(u),EV.shape[1]),-100000,dtype=np.int32)
    np.maximum.at(best,inv.ravel(),np.concatenate(allbest))
    # Antipodal negation preserves each seventh-order difference. It exchanges
    # outside layers j and 8-j, with identical score for these odd objectives.
    H=best.reshape(len(u),len(duals),5).astype(np.int64)@np.array([2,16,56,112,70])
    survivors=[]
    for i,r in enumerate(req):
        ok=np.all(H>=r,axis=1)
        if ok.any(): survivors.append((i,int(ok.sum())))
    print("face blocks",p,"matched signatures",int(sum(counts)),
          "common top vectors",len(u),
          "singleton cap",str(Fraction(int(H[:,0].max()),65536)),
          "profiles surviving",len(survivors),
          "target vectors",dict(survivors).get(target,0),flush=True)
    if 0<len(survivors)<=12:
        print("survivors (k,N0,N1,N2)",[(profiles[i][0],*profiles[i][1][:3]) for i,_ in survivors])

for p in [(8,),(7,1),(6,2),(5,3),(4,4),(6,1,1),(5,2,1)]:
    if time.monotonic()-start>210: break
    check(p)
```
