```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import comb, prod
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Project the even/odd extension onto layer sums with ONE MARKED COORDINATE.
# This is a necessary test for arbitrary f, without assuming any symmetries.
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def K(n,j,d):
    return sum((-1)**i*C(d,i)*C(n-d,j-i) for i in range(j+1))
D = (1,3,5,7)
T = sp.Matrix([[K(16,j,d) for d in D] for j in range(9)])
V = sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()*sp.diag(sp.Rational(1,32),1,1,1)
L = T*V
den = int(sp.ilcm(*(sp.denom(q) for q in L)))
rows = [[int(q*den) for q in row] for row in L.tolist()]
profiles = []
for k,n0,n1,n2 in product((85,86),range(2),range(17),range(121)):
    v = [k,2*n0-1,2*n1-16,2*n2-120]
    N = [n0,n1,n2]
    for j in range(3,9):
        t = den*C(16,j)+sum(a*b for a,b in zip(rows[j],v))
        if t % (2*den) or not 0 <= t <= 2*den*C(16,j): break
        N.append(t//(2*den))
    else: profiles.append((k,tuple(N),V*sp.Matrix(v)))

# B_j = number of positive weight-j points containing the marked coordinate i.
# H_j=16*B_j-j*N_j = sum_d Z_d K(14,j-1,d-1), where
# Z_d=d*A_d-16*sum_{S containing i, |S|=d} fhat(S).
# Indeed pair i with l: exchanges of i,l on layer j cancel unless exactly
# one belongs to S, giving -2*(1_{i in S}-1_{l in S})*K(14,j-1,d-1).
# Summing over l and passing from f to (1+f)/2 gives the identity.
M=sp.Matrix([[K(14,j-1,d-1) for d in D] for j in range(1,9)])
bases=[s for s in combinations(range(8),4) if M[list(s),:].det()]
def scaled(A):
    d=int(sp.ilcm(*(sp.denom(t) for t in A)))
    return np.array(A*d,dtype=np.int64),d
@lru_cache(None)
def tables(s):
    R=M[list(s),:].inv()
    return scaled(M*R),scaled(R)

# Find a strictly separating integer functional, verifying its sign exactly.
# A failure to find one is NOT an infeasibility certificate.
def sep(X):
    if not len(X): return "empty"
    if np.any(np.all(X==0,axis=1)): return None
    scale=np.maximum(1,np.amax(abs(X),axis=0))
    Y=X/scale
    active=[0]
    for _ in range(100):
        r=linprog(np.zeros(4),A_ub=-Y[active],b_ub=-np.ones(len(active)),
                  bounds=[(None,None)]*4,method="highs")
        if not r.success: return None
        values=Y@r.x
        i=int(np.argmin(values))
        if values[i]>0.01:
            c=r.x/scale
            for mag in (10**4,10**6,10**8,10**10):
                a=np.rint(c/max(abs(c))*mag).astype(np.int64)
                if (int(np.max(abs(X)))*int(np.sum(abs(a)))<2**62 and
                    np.min(X@a)>0): return tuple(map(int,a))
            return None
        if i in active: return None
        active.append(i)
    return None

start=time.monotonic()
stats=Counter()
eliminated=[]
for k,N,A in profiles:
    js=np.arange(1,9,dtype=np.int64)
    jN=js*np.array(N[1:],dtype=np.int64)
    lo=np.array([max(0,N[j]-C(15,j)) for j in js],dtype=np.int64)
    hi=np.array([min(N[j],C(15,j-1)) for j in js],dtype=np.int64)
    s=min(bases,key=lambda s:prod(int(hi[i]-lo[i]+1) for i in s))
    J=list(s)
    widths=hi[J]-lo[J]+1
    count=prod(map(int,widths))
    if count>18000000 or time.monotonic()-start>235:
        stats["budget skipped"]+=1
        continue
    (F,fd),(R,rd)=tables(s)
    # 64*a_{i,d} = 4*(d*A_d-Z_d); this is integral for a degree-7
    # Boolean function by integer multilinear expansion of (1-f)/2.
    shift=[4*rd*d*a for d,a in zip(D,A)]
    ed=int(sp.ilcm(*(sp.denom(v) for v in shift)))
    shift=np.array([int(v*ed) for v in shift],dtype=np.int64)
    DD=[]; WW=[]
    for base in range(0,count,32768):
        ids=np.arange(base,min(base+32768,count),dtype=np.int64)
        B=np.empty((len(ids),4),dtype=np.int64)
        for h in range(4):
            B[:,h]=lo[J[h]]+ids%widths[h]; ids//=widths[h]
        h=16*B-jN[J]
        bn=h@F.T+fd*jN
        ok=np.all((bn%(16*fd)==0)&(bn>=16*fd*lo)&(bn<=16*fd*hi),axis=1)
        h=h[ok]
        if not len(h): continue
        an=shift-4*ed*(h@R.T)
        ok=np.all(an%(rd*ed)==0,axis=1)
        if ok.any():
            DD.append(h[ok]); WW.append(an[ok,0]//(rd*ed))
    X=np.concatenate(DD) if DD else np.empty((0,4),dtype=np.int64)
    w=np.concatenate(WW) if WW else np.empty(0,dtype=np.int64)
    # Sum_i H_j=0 for each j, so a separator excludes the whole profile.
    c=sep(X)
    ca=c if c is not None else sep(X[w>=0])
    stats["checked"]+=1
    stats["excluded without alignment"]+=int(c is not None)
    stats["excluded with alignment"]+=int(ca is not None)
    if ca is not None:
        eliminated.append((k,*N[:3],tuple(j+1 for j in J),ca,c is not None))
    if (k,*N[:3])==(85,0,14,105):
        print("target: basis",tuple(j+1 for j in J),"raw",count,"local types",len(X),
              "aligned types",int(sum(w>=0)),"64*a_i distribution",sorted(Counter(map(int,w)).items()),
              "separator",c,"aligned separator",ca,flush=True)
print("totals",dict(stats))
print("certificates: k,N0,N1,N2,basis,integer separator (or empty),works unaligned")
for e in eliminated: print(e)
```
