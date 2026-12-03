```python
from math import comb, gcd, lcm
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import Matrix

# Try to remove the "fixed p" assumption for comparable growing blocks.
# Take a common prime step r. If (ri,rj) is forbidden, then on EACH
# step-r residue grid Delta_x^i Delta_y^j u = 0 mod r (Frobenius).
# For a grid of fixed dimensions K,L, r > 2^(K+L) lifts this to Z.
# Seek a finite structural certificate: EVERY coarse Boolean table in the
# resulting ideal is additive, not just bounded in singleton gain.
#
# For p=q -> infinity and equal weights, take r just below p/(K+1).
# Every residue grid has at least K+1 layer values on both axes. Since
# (E|S_{2p}|)^2/p -> 4/pi < 1.274, it suffices to test degree
# floor(1.274*(K+1)) on a K+K grid. Overlapping such grids then force
# (E_x^r-1)(E_y^r-1)u=0. Three different suitable primes can potentially
# remove the stride by Bezout. First test the necessary finite seed.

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

@lru_cache(None)
def alphabet(p):
    u=(np.arange(2**(p+1),dtype=np.int64)[:,None]>>np.arange(p+1))&1
    return u[:,1:]-u[:,:1]

@lru_cache(maxsize=2048)
def lifts(p,blob):
    z=np.frombuffer(blob,dtype=np.int64).reshape(-1,p)
    if not len(z):
        return tuple(map(tuple,np.eye(p,dtype=np.int64)))
    # Full rank mod 1009 certifies full real rank. Otherwise try an exact
    # nullspace on the selected rows, keeping ONLY verified identities.
    _,sel=rref(z.T,1009)
    if len(sel)==p:
        return ()
    out=[]
    for v in Matrix(z[sel].tolist()).nullspace():
        den=lcm(*(int(x.q) for x in v))
        h=tuple(int(x*den) for x in v)
        if 2*sum(map(abs,h))<2**62 and not np.any(z@np.array(h,dtype=np.int64)):
            out.append(h)
    return tuple(out)

def solve(p,q,d,timeout):
    # Unknowns w_lk=u_lk-u_l0-u_0k+u_00, l,k>=1. All additive
    # tables are w=0. Ignore forbidden pure levels, so every retained
    # equation is homogeneous in w. Full column rank proves additivity.
    eq=set()
    for i in range(1,p+1):
        for j in range(1,q+1):
            if i+j<=d:
                continue
            x=[(-1)**(i-l)*comb(i,l) if l<=i else 0 for l in range(1,p+1)]
            y=[(-1)**(j-k)*comb(j,k) if k<=j else 0 for k in range(1,q+1)]
            eq.add(tuple(np.outer(x,y).ravel()))
    trail=[]
    for iteration in range(7):
        C=np.array(list(eq),dtype=np.int64).reshape(-1,p*q)
        V=kernel(C,1009)
        trail.append(V.shape[1])
        if not V.shape[1] or monotonic()>timeout:
            return trail
        Ks={r:kernel(C,r).reshape(p,q,-1) for r in (2,3,5,7,11,13,17)}
        Ks[1009]=V.reshape(p,q,-1)
        old=len(eq)
        for trans in ([False] if p==q else [False,True]):
            P,Q=(q,p) if trans else (p,q)
            U=alphabet(P)
            for k in range(Q):
                for l in range(k+1,Q+1):
                    # Compatible Boolean row labels must have the same
                    # syndrome for EVERY characteristic, simultaneously.
                    sig=[]
                    for r,Z in Ks.items():
                        if trans:
                            Z=Z.transpose(1,0,2)
                        B=Z[:,l-1] if not k else Z[:,l-1]-Z[:,k-1]
                        H=kernel(B.T,r)
                        if H.shape[1]:
                            sig.append(U@H%r)
                    if not sig:
                        continue
                    _,rep,cls=np.unique(np.concatenate(sig,axis=1),axis=0,
                                        return_index=True,return_inverse=True)
                    z=U-U[rep[cls.ravel()]]
                    z=np.unique(z[np.any(z!=0,axis=1)],axis=0)
                    for h in lifts(P,z.tobytes()):
                        row=np.zeros((P,Q),dtype=np.int64)
                        row[:,l-1]=h
                        if k:
                            row[:,k-1]=-row[:,l-1]
                        eq.add(tuple((row.T if trans else row).ravel()))
                        if p==q:
                            eq.add(tuple(row.T.ravel()))
        if len(eq)==old:
            return trail
    return trail

end=monotonic()+253
for K in [4,5,6,7,8,9,10,11,12,13]:
    d=1274*(K+1)//1000
    tr=solve(K,K,d,end)
    print(f"{K}+{K}, cutoff {d}, remaining mixed dimensions {tr}:",
          "ADDITIVE SEED" if tr[-1]==0 else "unresolved",flush=True)
    if monotonic()>end:
        break
```
