```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import permutations
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from scipy.linalg import qr
from sympy import Matrix

# Rebuild the signed-Kostka screen, retaining actual boundary parameters.
P = [(p, (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)))
     for p in permutations(range(3))]
@lru_cache(None)
def blocks(u,s):
    return tuple((x,y,z,g,h) for x in range(1,u+1) for y in range(1,u+1)
                 for z in [s-x-y] if 1<=z<=u
                 for g in range(max(0,y-x),min(y,2)+1)
                 for h in range(max(0,z-y),min(z,2)+1))
@lru_cache(None)
def terms(B,M,u):
    x,y,z,g,h=B
    n=(x+g+h,y+h,z); l=(g+h,h,0); C=Counter()
    for p,sg in P:
        d=tuple(M*(n[i]-l[p[i]])+p[i]-i for i in range(3))
        if min(d)>=0 and max(d)<=M*u: C[tuple(sorted(d))]+=sg
    return {k:v for k,v in C.items() if v}
@lru_cache(None)
def pred(sh,d):
    ans=[]
    def f(i,left,t):
        if i==len(sh):
            if not left: ans.append(tuple(x for x in t if x))
            return
        nxt=sh[i+1] if i+1<len(sh) else 0
        for z in range(max(0,left-nxt),min(left,sh[i]-nxt)+1):
            f(i+1,left-z,t+(sh[i]-z,))
    f(0,d,())
    return ans
@lru_cache(maxsize=400000)
def K(sh,r):
    if not sh: return int(not r)
    if len(sh)>len(r): return 0
    x=y=0
    for i,v in enumerate(sh):
        x+=v; y+=r[-1-i]
        if x<y: return 0
    if len(sh)==1: return 1
    return sum(K(t,r[:-1]) for t in pred(sh,r[-1]))
@lru_cache(maxsize=400)
def design(Bs,M,u):
    T=[terms(B,M,u) for B in Bs]; keys=sorted(set().union(*T))
    ind={k:i for i,k in enumerate(keys)}
    A=np.zeros((len(Bs),len(keys)),dtype=np.int64)
    for i,row in enumerate(T):
        for k,v in row.items(): A[i,ind[k]]=v
    return A,keys
def mat(X,Y,d,e,mu,M):
    A,U=design(X,M,mu[0]); B,V=design(Y,M,mu[0])
    shape=tuple(M*x for x in mu)
    C=np.array([[K(shape,tuple(sorted(x for x in s+t+(M*d,M*e) if x)))
                 for t in V] for s in U],dtype=np.int64).reshape(len(U),len(V))
    assert 36*int(C.max(initial=0)) < 2**63
    return A@C@B.T
def hits(mu):
    N,u=sum(mu),mu[0]
    for d in range(1,u+1):
        for e in range(d,u+1):
            S=N-d-e
            for i in range(3,S//2+1):
                X,Y=blocks(u,i),blocks(u,S-i)
                if not X or not Y: continue
                mask=mat(X,Y,d,e,mu,1)==3
                if i==S-i: mask=np.triu(mask)
                xx,yy=np.nonzero(mask)
                if not len(xx): continue
                ix,rx=np.unique(xx,return_inverse=True)
                iy,ry=np.unique(yy,return_inverse=True)
                H2=mat(tuple(X[k] for k in ix),tuple(Y[k] for k in iy),d,e,mu,2)[rx,ry]
                for j,k,h in zip(xx,yy,H2):
                    x,y,z,g1,g2=X[j]; w,v,t,g5,g6=Y[k]
                    yield (x,y,z,d,w,v,t,e,g1,g2,g5,g6)+mu[1:],int(h)

# LR tableau polytope in row multiplicities z[i,j]. The free entries are
# z[i,j] for 1<=j<=i<7. Row and letter totals fix the remaining entries.
# Parameter vector p = (eight row sizes, four interacting gaps, mu[1:]).
@lru_cache(None)
def normals(m):
    free=[(i,j) for i in range(7) for j in range(1,min(i+1,m))]
    D=len(free); Q=12+m-1
    E=np.eye(D+Q,dtype=np.int64)
    Z=np.zeros((8,m,D+Q),dtype=np.int64)
    for i in range(8): Z[i,0]=E[D+i]
    for j in range(1,m):
        Z[7,j]=E[D+11+j]; Z[7,0]-=Z[7,j]
    for k,(i,j) in enumerate(free):
        Z[i,j]+=E[k]; Z[i,0]-=E[k]; Z[7,j]-=E[k]; Z[7,0]+=E[k]
    R=list(Z.reshape(-1,D+Q))
    for i in range(8):
        for j in range(1,m):
            R.append(Z[:i,j-1].sum(0)-Z[:i+1,j].sum(0))
    for g,i in enumerate((1,2,5,6)):
        for j in range(m):
            R.append(E[D+8+g]+Z[i-1,:j].sum(0)-Z[i,:j+1].sum(0))
    R=np.unique(np.array(R),axis=0)
    R=R[np.any(R[:,:D]!=0,axis=1)]
    return R[:,:D].copy(),R[:,D:].copy()

# A y>=0 with y*A=0 and y*B*p=0 forces every supported slack to
# vanish. The SAME integer certificate applies on the whole hyperplane
# (y*B)*p'=0. Search numerically, but accept only checked exact identities
# and a nonzero exact minor. No LP success flag certifies a dimension.
def certificate(A,B,p):
    b=B@p; n,D=A.shape
    T=csr_matrix(np.column_stack((-A,-b,np.eye(n))))
    opt=linprog(np.r_[np.zeros(D+1),-np.ones(n)],A_ub=T,b_ub=np.zeros(n),
                bounds=[(None,None)]*(D+1)+[(0,1)]*n,method="highs")
    if not opt.success: return None
    y=[Fraction(float(x)).limit_denominator(4096) for x in -opt.ineqlin.marginals]
    den=lcm(*(q.denominator for q in y))
    Y=[int(q*den) for q in y]
    if min(Y)<0 or not max(Y) or sum(Y)*max(1,int(abs(A).max()),int(abs(B).max()))>=2**50:
        return None
    Y=np.array(Y,dtype=np.int64); w=Y@B
    if np.any(Y@A) or int(w@p)!=0: return None
    C=A[Y>0]; k=D-2
    if len(C)<k: return None
    _,_,ii=qr(C.T.astype(float),mode="economic",pivoting=True)
    F=C[ii[:k]]
    _,_,jj=qr(F.astype(float),mode="economic",pivoting=True)
    # Certify rank >= D-2 by elimination modulo a prime. Failure is inconclusive.
    G=F[:,jj[:k]].copy()%1009
    for j in range(k):
        nz=np.flatnonzero(G[j:,j])
        if not len(nz): return None
        t=j+int(nz[0]); G[[j,t]]=G[[t,j]]
        v=pow(int(G[j,j]),-1,1009)
        G[j+1:]=(G[j+1:]-(G[j+1:,j:j+1]*v%1009)*G[j])%1009
    assert sum(abs(int(v)) for v in w)*64<2**63
    return w

start=monotonic(); groups=defaultdict(list)
for N in range(15,21):
    mus=sorted({(u,)*p+(v,)*q for u in range(6,9) for v in range(1,u)
                for p in range(1,7) for q in range(1,8-p)
                if p+q>=3 and p*u+q*v==N})
    for mu in mus:
        for par,h in hits(mu):
            if h not in (5,6):
                print("DISCREPANCY",mu,par,3,h,flush=True); raise SystemExit
            groups[len(mu)].append((par,h))
print("doubled histogram",dict(Counter(h for rows in groups.values() for _,h in rows)),
      "seconds",round(monotonic()-start,1),flush=True)

rng=np.random.default_rng(20261204)
total=Counter()
for m,rows in sorted(groups.items()):
    A,B=normals(m)
    P0=np.array([p for p,h in rows]); H=np.array([h for p,h in rows])
    perm=rng.permutation(len(H)); P0=P0[perm]; H=H[perm]
    failed=[]; hist=Counter(); ncert=0
    while len(H) and monotonic()-start<260:
        w=certificate(A,B,P0[0])
        if w is None:
            failed.append((P0[0].tolist(),int(H[0])))
            P0=P0[1:]; H=H[1:]; continue
        take=P0@w==0
        assert take[0]
        hist.update(map(int,H[take])); ncert+=1
        H=H[~take]; P0=P0[~take]
    total.update(hist)
    print("height",m,"all-scale certified H2",dict(hist),"hyperplanes",ncert,
          "failed",len(failed),"first",failed[:1],"unprocessed",len(H),
          "seconds",round(monotonic()-start,1),flush=True)
print("ALL-SCALE TOTAL",dict(total))
```
