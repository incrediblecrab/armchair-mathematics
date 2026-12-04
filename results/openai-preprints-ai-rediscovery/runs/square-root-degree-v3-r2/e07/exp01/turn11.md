```python
from itertools import product
from math import comb
from collections import Counter
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, eye, hstack, vstack

# A five-coordinate symmetric face has 64 possible tables. Pair each
# outside point with its antipode, retaining the representative of weight
# j<=5. The histogram of face tables in each j has INTEGER entries.
# Besides parity-moment equalities, use integer layer-budget cuts:
# sum floor(cost/d)*hist <= floor(total/d), for positive and negative cells.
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
sz=np.array([C(16,j) for j in range(9)])
profiles=[]
for k,n0,n1,n2 in product((85,86),range(2),range(17),range(121)):
    t=den*sz+rows@np.array([k,2*n0-1,2*n1-16,2*n2-120])
    if np.all((t%(2*den)==0)&(t>=0)&(t<=2*den*sz)):
        profiles.append((k,t//(2*den)))
assert len(profiles)==64
m,l=5,11
f=np.array(list(product((-1,1),repeat=6)),dtype=np.int64)
mass=np.array([C(11,j) for j in range(6)],dtype=np.int64)
w=np.array([C(5,i) for i in range(6)])
Z=[]
for s in range(6):
    v=f@np.array([K(5,h,s) for h in range(6)])
    Z.append(v//np.gcd.reduce(v))
eq=[]
def moments(v,last,d,p):
    for s in range(last,6):
        dd=d+7-s
        if dd>=11: continue
        z=v*Z[s]
        g=np.gcd.reduce(z)
        if not g: continue
        z//=g
        pp=(p+1+s)%2
        for k in range(dd+1,12):
            if k%2!=pp: continue
            u=np.array([K(11,k,j) for j in range(6)])
            eq.append((u//np.gcd.reduce(u))[:,None]*z)
        moments(z,s,dd,pp)
moments(np.ones(64,dtype=np.int64),0,0,0)
nm=len(eq)
pos=np.zeros((8,6,64),dtype=np.int64)
neg=pos.copy()
for j,h in product(range(6),range(6)):
    a=j+h
    if a==8: continue
    r=min(a,16-a)
    p=(f[:,h]==(1 if a<8 else -1))
    pos[r,j]+=w[h]*p
    neg[r,j]+=w[h]*~p
eq=np.array(eq+list(pos))
ineq=[]; indices=[]
for a,arr in enumerate((pos,neg)):
    for h in range(8):
        for d in range(2,12):
            row=arr[h]//d
            if row.any() and np.any(row*d!=arr[h]):
                ineq.append(row);indices.append((a,h,d))
ineq=np.array(ineq)
E=eq.reshape(len(eq),-1)
U=ineq.reshape(len(ineq),-1)
es=np.maximum(1,abs(E).max(axis=1))
us=np.maximum(1,U.max(axis=1))
e,u=len(E),len(U)
M=csr_matrix(np.repeat(np.eye(6),64,axis=1))
AE=vstack((hstack((M,csr_matrix((6,2*e+u)))),
           hstack((csr_matrix(E/es[:,None]),eye(e),-eye(e),csr_matrix((e,u))))),format="csr")
AU=hstack((csr_matrix(U/us[:,None]),csr_matrix((u,2*e)),-eye(u)),format="csr")
cost=np.r_[np.zeros(384),np.ones(2*e+u)]
def verify(ye,yu,tar,lim,mask):
    # All numerical LP output is used only to propose the integer cut.
    y=np.r_[ye/es,np.minimum(0,yu)/us]
    if not np.max(abs(y)): return False
    y/=np.max(abs(y))
    for mag in (10**5,10**8,10**11,10**14):
        a=np.rint(y*mag).astype(np.int64)
        # Object arithmetic: no overflow in certificate verification.
        ia=a[:e].astype(object); ib=a[e:].astype(object)
        score=(ia@E+ib@U).reshape(6,64)
        bound=sum(int(mass[j])*max(score[j,mask[j]]) for j in range(6))
        if ia@tar+ib@lim>bound: return True
    return False

def run(tar,lim,mask):
    if not np.all(mask.any(axis=1)): return True
    ub=np.r_[np.where(mask.ravel(),np.inf,0),np.full(2*e+u,np.inf)]
    r=linprog(cost,A_ub=AU,b_ub=lim/(1024*us),A_eq=AE,
              b_eq=np.r_[mass/1024,tar/(1024*es)],bounds=np.column_stack((ub*0 if False else np.zeros(len(ub)),ub)),
              method="highs")
    assert r.success,r.message
    if r.fun<=1e-10: return False
    return verify(r.eqlin.marginals[6:],r.ineqlin.marginals,tar,lim,mask)
stats=Counter()
remaining=[]
for k,N in profiles:
    tar=np.r_[np.zeros(nm,dtype=np.int64),N[:8]]
    cap=np.stack((N[:8],sz[:8]-N[:8]))
    lim=np.array([cap[a,h]//d for a,h,d in indices])
    mask=np.all(pos<=cap[0,:,None,None],axis=0)&np.all(neg<=cap[1,:,None,None],axis=0)
    if run(tar,lim,mask):
        stats["excluded without branching"]+=1
        continue
    alive=[]
    for t in np.flatnonzero(mask[0]):
        mk=mask.copy();mk[0]=False;mk[0,t]=True
        # The corner face is mandatory and occurs once, so remove its
        # known contributions before testing the other orbit costs.
        mk[1:] &= np.all(pos[:,1:]<=cap[0,:,None,None]-pos[:,0,t,None,None],axis=0)
        mk[1:] &= np.all(neg[:,1:]<=cap[1,:,None,None]-neg[:,0,t,None,None],axis=0)
        if not run(tar,lim,mk): alive.append(int(t))
    if alive:
        stats["open"]+=1
        remaining.append((k,int(N[1]),int(N[2]),alive))
    else: stats["excluded on corner branches"]+=1
    if time.monotonic()-start>235:
        print("time cutoff",flush=True)
        break
print("S5 x trivial(11):",nm,"moment equations,",len(indices),"integer capacity cuts")
print("counts",dict(stats),"unprocessed",64-sum(stats.values()))
print("survivors (32*A,N1,N2,corner table indices)",remaining)
```
