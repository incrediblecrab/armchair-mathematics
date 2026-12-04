```python
from math import comb, gcd, lcm
from itertools import product
from functools import reduce
from collections import Counter
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack

# Unrestricted two-point relaxation of the even-to-odd extension.
# C(x,y) = E_pi f(pi x) f(pi y). Every row is itself the extension
# of its even half, with precisely the SAME Fourier cap. Fix x of
# weight a. The row is symmetric separately on x and its complement;
# its high Walsh coefficients vanish on every two-block Fourier orbit.
# No invariance of f is assumed. The known layer counts determine exact
# row sums and Frechet bounds, not merely bounds on the objective.
start=time.monotonic()
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def K(n,k,h):
    return sum((-1)**i*C(h,i)*C(n-h,k-i) for i in range(k+1))
D=(1,3,5,7)
T=sp.Matrix([[K(16,j,d) for d in D] for j in range(9)])
L=T*sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()*sp.diag(sp.Rational(1,32),1,1,1)
den=int(sp.ilcm(*(sp.denom(v) for v in L)))
rows=np.array(den*L,dtype=np.int64)
sz=np.array([C(16,j) for j in range(9)],dtype=np.int64)
profiles=[]
for k,n0,n1,n2 in product((85,86),range(2),range(17),range(121)):
    t=den*sz+rows@np.array([k,2*n0-1,2*n1-16,2*n2-120])
    if np.all((t%(2*den)==0)&(t>=0)&(t<=2*den*sz)):
        profiles.append((k,t//(2*den)))
assert len(profiles)==64

def canon(a,b,t):
    # Exchange the two arguments, or complement either, keeping track
    # of the forced sign. A sign-reversing stabilizer forces zero.
    orb=[]
    for i,j in product(range(2),repeat=2):
        p,q=(16-a if i else a),(16-b if j else b)
        r=(t,a-t,b-t,16-a-b+t)[2*i+j]
        orb.append(((min(p,q),max(p,q),r),(-1)**(i+j)))
    key=min(x for x,s in orb)
    signs={s for x,s in orb if x==key}
    return key, (0 if len(signs)==2 else signs.pop())

table={(a,b,t):canon(a,b,t) for a in range(9) for b in range(17)
       for t in range(max(0,a+b-16),min(a,b)+1)}
keys=sorted({x for x,s in table.values() if s})
ind={key:i for i,key in enumerate(keys)}
V=len(keys)
def add(row,a,b,t,c):
    key,sg=table[a,b,t]
    if sg: row[ind[key]]+=sg*c

eq=[]; rhs=[]
for a in range(9):
    for d in (9,11,13,15):
        for p in range(max(0,d-(16-a)),min(d,a)+1):
            row=np.zeros(V,dtype=np.int64)
            for i,j in product(range(a+1),range(17-a)):
                add(row,a,i+j,i,K(a,i,p)*K(16-a,j,d-p))
            if np.any(row):
                eq.append(row//np.gcd.reduce(row)); rhs.append(None)
    for b in range(a,9):
        row=np.zeros(V,dtype=np.int64)
        for t in range(max(0,a+b-16),min(a,b)+1):
            add(row,a,b,t,C(a,t)*C(16-a,b-t))
        if np.any(row):
            eq.append(row); rhs.append((a,b))

E=np.array(eq)
scale=np.max(abs(E),axis=1)
R=csr_matrix(E/scale[:,None])
AE=vstack((hstack((R,-np.ones((len(E),1)))),
           hstack((-R,-np.ones((len(E),1))))),format="csr")
mden=lcm(*map(int,sz))
stats=Counter(); openp=[]
print("orbit variables",V,"extension and mass equations",len(E),"mean denominator",mden,flush=True)

for k,N in profiles:
    # mn/mden is the exact layer mean. Store all box endpoints with the
    # same denominator. Store equality RHS with the square denominator.
    mn=(2*N-sz)*(mden//sz)
    lo=np.array([-mden+abs(int(mn[a]+mn[b])) for a,b,t in keys])
    hi=np.array([mden-abs(int(mn[a]-mn[b])) for a,b,t in keys])
    for h,(a,b,t) in enumerate(keys):
        if a==b==t:
            lo[h]=hi[h]=mden
    bn=np.array([0 if x is None else int(sz[x[1]])*int(mn[x[0]])*int(mn[x[1]])
                 for x in rhs],dtype=object)
    br=np.array([int(x)/mden**2 for x in bn])/scale
    r=linprog(np.r_[np.zeros(V),1],A_ub=AE,b_ub=np.r_[br,-br],
              bounds=list(zip(lo/mden,hi/mden))+[(0,None)],method="highs")
    assert r.success,r.message
    cert=False
    if r.fun>1e-8:
        y=(r.ineqlin.marginals[:len(E)]-r.ineqlin.marginals[len(E):])/scale
        y/=np.max(abs(y))
        for mag in (10**5,10**8,10**11,10**14):
            z=np.rint(y*mag).astype(np.int64)
            I=np.flatnonzero(z)
            z=z[I].astype(object)
            w=z@E[I]
            upper=mden*sum(max(int(v)*int(a),int(v)*int(b)) for v,a,b in zip(w,lo,hi))
            lower=mden*sum(min(int(v)*int(a),int(v)*int(b)) for v,a,b in zip(w,lo,hi))
            val=z@bn[I]
            if val>upper or val<lower:
                cert=True
                break
    if cert: stats["exactly excluded"]+=1
    else:
        stats["not excluded"]+=1
        openp.append((k,*map(int,N[:3])))
    if (k,*N[:3])==(85,0,14,105):
        print("target slack",r.fun,"exact exclusion",cert,flush=True)
    if time.monotonic()-start>235:
        print("budget cutoff"); break
print("unrestricted two-point results",dict(stats),"unprocessed",64-sum(stats.values()))
print("not excluded",openp)
```
