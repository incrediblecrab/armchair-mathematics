```python
from math import comb, lcm
from fractions import Fraction as F
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import Matrix

# Extend the 13-by-13 additive seed to UNEQUAL weights, with a strict
# buffer for the asymptotic reduction. For w in [a,b] retain the union
# of the ideals i*w+j <= (224/25)*(1+w). Here 224/25 = 14*0.64,
# strictly greater than 14*2/pi. An additive seed for this larger ideal
# certifies the entire interval, without rounding approximations.
P=13
ell=1009
fields=(2,3,5,7,11,13,17,ell)
H=F(224,25)
end=monotonic()+254

def rref(A,r):
    A=A.copy()%r
    k=0; piv=[]
    for j in range(A.shape[1]):
        if k==len(A):
            break
        ids=np.flatnonzero(A[k:,j])
        if not len(ids):
            continue
        i=k+int(ids[0])
        if i!=k:
            A[[i,k]]=A[[k,i]]
        row=A[k]*pow(int(A[k,j]),-1,r)%r
        A=(A-np.outer(A[:,j],row))%r
        A[k]=row
        piv.append(j); k+=1
    return A[:k],piv

def kernel(A,r):
    R,piv=rref(A,r)
    free=[j for j in range(A.shape[1]) if j not in piv]
    V=np.zeros((A.shape[1],len(free)),dtype=np.int64)
    V[free]=np.eye(len(free),dtype=np.int64)
    V[piv]=(-R[:,free])%r
    return V

u=(np.arange(2**(P+1),dtype=np.int64)[:,None]>>np.arange(P+1))&1
U=u[:,1:]-u[:,:1]
I=np.eye(P,dtype=np.int64)
basis=[np.array([(-1)**(i-l)*comb(i,l) if l<=i else 0
                 for l in range(1,P+1)],dtype=np.int64) for i in range(P+1)]

@lru_cache(maxsize=600)
def lift(keys):
    if not keys:
        return ()
    # Hash collisions MERGE congruence classes, hence only weaken the
    # identities. No injectivity of this hash is used for soundness.
    sig=np.zeros(len(U),dtype=np.uint64)
    for r,blob in keys:
        A=np.frombuffer(blob,dtype=np.int64).reshape(-1,P)
        V=U@A.T%r
        for c in V.T:
            sig=sig*np.uint64(1000003)+c.astype(np.uint64)
    _,rep,cls=np.unique(sig,return_index=True,return_inverse=True)
    z=U-U[rep[cls.ravel()]]
    z=z[np.any(z!=0,axis=1)]
    if not len(z):
        return tuple(tuple(map(int,v)) for v in I)
    _,sel=rref(z.T,ell)
    if len(sel)==P:
        return ()
    out=[]
    for v in Matrix(z[sel].tolist()).nullspace():
        den=lcm(*(int(x.q) for x in v))
        h=tuple(int(x*den) for x in v)
        if 2*sum(map(abs,h))<2**62 and not np.any(z@np.array(h,dtype=np.int64)):
            out.append(h)
    return tuple(out)

def cut(a,b):
    return frozenset((i,j) for i in range(1,P+1) for j in range(1,P+1)
                     if min((i-H)*a+j-H,(i-H)*b+j-H)>0)

@lru_cache(None)
def seed(forbid):
    # Reuse known identities from WEAKER systems when strengthening a cut.
    eq={np.outer(basis[i],basis[j]).tobytes() for i,j in forbid}
    for previous,extra in learned:
        if previous<=forbid:
            eq.update(extra)
    symmetric=all((j,i) in forbid for i,j in forbid)
    trail=[]
    for it in range(10):
        C=np.frombuffer(b''.join(sorted(eq)),dtype=np.int64).reshape(-1,P*P)
        V=kernel(C,ell)
        trail.append(V.shape[1])
        if not V.shape[1] or monotonic()>end:
            break
        Z={r:(V if r==ell else kernel(C,r)).reshape(P,P,-1) for r in fields}
        old=len(eq)
        for trans in ([False] if symmetric else [False,True]):
            for k in range(P):
                for l in range(k+1,P+1):
                    keys=[]
                    for r,Z0 in Z.items():
                        X=Z0.swapaxes(0,1) if trans else Z0
                        B=X[:,l-1] if not k else X[:,l-1]-X[:,k-1]
                        L=kernel(B.T,r)
                        if L.shape[1]:
                            # Canonical row-space basis, increasing cache hits.
                            A,_=rref(L.T,r)
                            keys.append((r,A.tobytes()))
                    for h in lift(tuple(keys)):
                        row=np.zeros((P,P),dtype=np.int64)
                        row[:,l-1]=h
                        if k:
                            row[:,k-1]=-row[:,l-1]
                        eq.add((row.T if trans else row).tobytes())
                        if symmetric:
                            eq.add(row.T.tobytes())
        if len(eq)==old:
            break
    learned.append((forbid,eq))
    return trail

learned=[]
ok=[]; stuck=[]
def visit(a,b,depth=0):
    trail=seed(cut(a,b))
    print("squared-weight interval",a,b,"mixed nullities",trail,flush=True)
    if trail[-1]==0:
        ok.append((a,b))
    elif monotonic()>end or depth>=4 or a==b:
        stuck.append((a,b))
    else:
        m=(a+b)/2
        if cut(a,m)==cut(a,b) and cut(m,b)==cut(a,b):
            # A midpoint need not separate the two extremal ideals; the
            # next subdivisions may. Don't mistake this for an exclusion.
            pass
        visit(m,b,depth+1)
        if monotonic()<end:
            visit(a,m,depth+1)
        else:
            stuck.append((a,m))

visit(F(11,20),F(1))
print("certified seed intervals",ok,"not certified",stuck,flush=True)

# Consequence for an interval with a certified seed: p=q=n -> infinity,
# block weights (sqrt(w),1). The gain envelope squared is uniformly
# (2/pi+o(1))*(1+w)*n on compact w-ranges, by the CLT. Choose three
# distinct primes r,s,t just below n/14, still large enough that the
# gain envelope squared is < r*H*(1+w) (and likewise for s,t).
# Mod each prime r, Frobenius transfers the forbidden fine differences
# (ri,rj) to forbidden ordinary differences (i,j) on every stride-r
# 14-by-14 subgrid. They lift since the coarse absolute stencil bound
# is <=2^26<r eventually. Every pair of adjacent cells in each residue
# grid sits in such a window, so D^x_r D^y_r u=0 everywhere.
#
# Three-stride elimination: for distinct strides r,s, D^x_r D^x_s u
# has both y-periods r,s, hence is y-constant by Fine-Wilf, since
# n+1>=r+s. For fixed y set v(x)=D^y_1 u(x,y), a ternary sequence.
# Now D^x_r v has x-periods s,t, hence is constant since n+1-r>=s+t.
# This constant is zero: four successive values along a stride-r
# progression in v cannot have a common nonzero integer increment.
# Thus v has x-periods r,s and is constant, again by Fine-Wilf.
# This proves additivity of the original Boolean table, which forces
# it to depend on at most one block.
```
