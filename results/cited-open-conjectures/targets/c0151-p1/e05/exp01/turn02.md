```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from itertools import combinations
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

rng = np.random.default_rng(413308)
deadline = time.monotonic() + 225
counts, best, seen = Counter(), {}, set()

@lru_cache(None)
def layout(k):
    E = list(combinations(range(k), 2))
    eid = {e:i for i,e in enumerate(E)}
    I,J = np.array(E).T
    Q = np.array([[eid[e] for e in combinations(q,2)]
                  for q in combinations(range(k),4)])
    D = csr_matrix((np.ones(Q.size,dtype=np.int64),
                    (np.repeat(np.arange(len(Q)),6),Q.ravel())),
                   shape=(len(Q),len(E)))
    return I,J,Q,D

def colors(A):
    k = len(A)
    nbr = [tuple(map(int,np.flatnonzero(row))) for row in A]
    c = [-1]*k
    def visit():
        todo = [i for i in range(k) if c[i]<0]
        if not todo:
            return True
        used = {i:{c[j] for j in nbr[i] if c[j]>=0} for i in todo}
        i = max(todo,key=lambda j:(len(used[j]),len(nbr[j])))
        for v in range(min(2,max(c)+1)+1):
            if v not in used[i]:
                c[i]=v
                if visit():
                    return True
                c[i]=-1
        return False
    return visit()

def wheel(h):
    return [(i,(i+1)%h) for i in range(h)]+[(i,h) for i in range(h)]

def seed(k,kind):
    if kind==0:
        E=[(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(0,5),(4,5),(4,6),(5,6),(3,6)]
    elif kind==1:
        E=wheel(7)
    elif kind==2:
        E=list(combinations(range(3),2))+[(i,j+3) for i in range(3)
                                         for j in range(3) if i!=j]+[(6,i) for i in (3,4,5)]
    elif k>=11:
        # Hajos join: remove edge (0,1) from both wheels, identify 0, join the two 1s.
        half=[e for e in wheel(5) if e!=(0,1)]
        f=lambda i: i+5 if i else 0
        E=half+[(f(i),f(j)) for i,j in half]+[(1,6)]
    else:
        E=wheel(5)
    A=np.zeros((k,k),dtype=int)
    for i,j in E:
        A[i,j]=A[j,i]=1
    for i,j in rng.permutation(list(combinations(range(k),2))):
        S=np.flatnonzero(A[i]&A[j])
        if not A[i,j] and not A[np.ix_(S,S)].any():
            A[i,j]=A[j,i]=1
    assert not colors(A)
    return A

def pinned(A):
    # Keep a minimal non-3-colorable subgraph and one triangle, not the entire seed.
    k=len(A)
    I,J,_,_=layout(k)
    P=A.copy()
    for j in rng.permutation(np.flatnonzero(A[I,J])):
        a,b=I[j],J[j]
        P[a,b]=P[b,a]=0
        if colors(P):
            P[a,b]=P[b,a]=1
    tris=[s for s in combinations(range(k),3) if all(A[e] for e in combinations(s,2))]
    for a,b in combinations(tris[int(rng.integers(len(tris)))],2):
        P[a,b]=P[b,a]=1
    return P[I,J]

def factors(A,w):
    d=np.sqrt(w)
    lam,U=np.linalg.eigh(d[:,None]*A*d)
    return tuple(U[:,s]*np.sqrt(np.abs(lam[s]))/d[:,None]
                 for s in (lam>1e-11,lam< -1e-11))

def gram_stats(A,w,V):
    v=V.astype(object)
    K=v@v.T
    return int(w@(A*K)@w),int(w@(K*K)@w)

def examine(A,w,stage,regime):
    key=(A.tobytes(),tuple(w))
    if key in seen:
        return
    seen.add(key)
    k=len(A)
    I,J,Q,_=layout(k)
    assert np.max(A[I,J][Q].sum(axis=1))<=5 and not colors(A)
    tri=next(s for s in combinations(range(k),3) if all(A[e] for e in combinations(s,2)))
    F,N=factors(A,w)
    n=int(w.sum())
    P=int(w@A@w)
    for scale in (2**16,2**24,2**32):
        V=np.rint(scale*F).astype(np.int64)
        T=np.rint(scale*N).astype(np.int64)
        L,H=gram_stats(A,w,V)
        M,D=gram_stats(A,w,T)
        assert L>0 and M<0 and H>0 and D>0
        lo=Fraction(9*L*L,4*n*n*H)
        hi=Fraction(9*(P*D-M*M),4*n*n*D)
        assert lo<=hi
        if lo>1:
            print("CROSSING",list(zip(I[A[I,J]>0].tolist(),J[A[I,J]>0].tolist())),
                  "weights",w.tolist(),"triangle",tri,"maximum four-set edges",
                  int(np.max(A[I,J][Q].sum(axis=1))),"V",V.tolist(),
                  "L,H,n",L,H,n,flush=True)
            raise SystemExit
        if hi<1:
            break
    counts["certified strict below" if hi<1 else "unresolved"]+=1
    if regime not in best or lo>best[regime][0]:
        best[regime]=(lo,hi,A.copy(),w.copy(),tri,stage,L,H,M,D,P,scale)

def weight_step(A,w,floor,cap):
    # Exact maximization of L^2/H on each integer two-cell transfer line.
    V=np.rint(512*factors(A,w)[0]).astype(np.int64)
    K=V@V.T
    C=A*K
    D=K*K
    z=w.copy()
    for _ in range(16):
        g=C@z
        h=D@z
        L=int(z@g)
        H=int(z@h)
        assert L>0 and H>0
        num,den=L*L,H
        move=None
        for i,j in combinations(range(len(z)),2):
            a,b=2*int(g[i]-g[j]),-2*int(C[i,j])
            c,d=2*int(h[i]-h[j]),int(D[i,i]+D[j,j]-2*D[i,j])
            left=max(floor-int(z[i]),int(z[j])-cap)
            right=min(cap-int(z[i]),int(z[j])-floor)
            for t in range(left,right+1):
                u=L+t*(a+b*t)
                v=H+t*(c+d*t)
                if u>0 and u*u*den>num*v:
                    num,den,move=u*u,v,(i,j,t)
        if move is None:
            break
        i,j,t=move
        z[i]+=t
        z[j]-=t
        counts["integer pair transfers"]+=1
    return z

def edge_step(A,w,V,pin):
    k=len(w)
    I,J,Q,D4=layout(k)
    m=len(I)
    K=V@V.T
    c=w[I]*w[J]*K[I,J]
    # Every row is a Turan inequality for an integer replication of the cells.
    Z=[np.ones(k,dtype=int),w]
    for cut in np.unique(w):
        Z.extend([np.minimum(w,cut),np.maximum(0,w-cut)])
    for col in V.T:
        for sign in (-1,1):
            z=np.maximum(0,sign*col)
            if np.any(z):
                Z.append(np.rint(60*w*z/max(w*z)).astype(int))
    Z.extend(rng.binomial(1,rng.uniform(.35,.9),k) for _ in range(65))
    Z=np.unique(np.array(Z),axis=0)
    Z=Z[np.count_nonzero(Z,axis=1)>=3]
    D=vstack([D4,csr_matrix(Z[:,I]*Z[:,J])],format="csr")
    rhs=np.r_[np.full(len(Q),5),Z.sum(axis=1)**2//3]
    Dmax=int(D.data.max())
    den=2**18
    zero=np.zeros(m,dtype=int)
    upper=((c>0)|(pin>0)).astype(int)
    H=gram_stats(A,w,V)[1]
    n=int(w.sum())

    def relax(l,u):
        lp=linprog(-c,A_ub=D,b_ub=rhs,bounds=np.column_stack([l,u]),
                   method="highs-ds")
        if not lp.success:
            raise RuntimeError(lp.message)
        y=np.rint(den*np.maximum(-lp.ineqlin.marginals,0)).astype(np.int64)
        assert Dmax*sum(map(int,y))+den*int(np.max(np.abs(c)))<2**62
        red=den*c-D.T@y
        v=(sum(int(a)*int(b) for a,b in zip(y[y!=0],rhs[y!=0]))
           +sum(map(int,np.maximum(red,0)*u))+sum(map(int,np.minimum(red,0)*l)))//den
        return lp.x,v

    # This first bound has NO pinned edges and applies to all K4-free topologies.
    _,global_ub=relax(zero,(c>0).astype(int))
    assert global_ub>=0
    counts["unrestricted witness tests"]+=1
    if 9*global_ub**2<=n*n*H:
        counts["witnesses excluded for EVERY topology"]+=1

    inc=A[I,J]*upper
    val=int(c@inc)
    stop=min(deadline,time.monotonic()+(1.15 if k<=14 else 1.7))
    stack=[(pin.copy(),upper)]
    while stack and time.monotonic()<stop:
        l,u=stack.pop()
        if np.any(D@l>rhs):
            continue
        x,bound=relax(l,u)
        counts["pinned LP nodes"]+=1
        if bound<=val:
            continue
        v=(x>=.5).astype(int)
        if int(c@v)>val and np.all(D@v<=rhs):
            inc,val=v.copy(),int(c@v)
        if bound<=val:
            continue
        free=np.flatnonzero(l<u)
        if len(free)==0:
            continue
        j=free[np.argmax(np.minimum(x[free],1-x[free]))]
        u0,l1=u.copy(),l.copy()
        u0[j],l1[j]=0,1
        children=[(l,u0),(l1,u)]
        stack.extend(children if x[j]>=.5 else reversed(children))
    counts["proved pinned optimum" if not stack else "limited pinned search"]+=1
    assert np.all(inc>=pin) and np.all(D@inc<=rhs)
    if np.any(inc>A[I,J]) and np.any(inc<A[I,J]):
        counts["updates adding AND deleting"]+=1
    B=np.zeros_like(A)
    B[I,J]=B[J,I]=inc
    return B

for trial in range(150):
    if time.monotonic()>=deadline:
        break
    k=(10,14,12,18,11,16,13,20)[trial%8]
    A=seed(k,(trial+trial//8)%4)
    floor=1
    regime=("free","capped")[(trial+trial//8)%2]
    n=(8,15,20)[trial%3]*k
    cap=n-k+1 if regime=="free" else 2*n//k
    w=np.full(k,n//k,dtype=int)
    for _ in range(k*4):
        i,j=rng.choice(k,2,replace=False)
        t=int(rng.integers(0,min(w[j]-floor,cap-w[i])+1))
        w[i]+=t
        w[j]-=t
    counts["seeds"]+=1
    counts["order "+str(k)]+=1
    examine(A,w,"seed",regime)
    for step in range(4):
        if time.monotonic()>=deadline:
            break
        F=factors(A,w)[0]
        sigma=(0,.18,.42,.09)[step]
        V=np.rint(128*(F+sigma*rng.normal(size=F.shape))).astype(np.int64)
        B=edge_step(A,w,V,pinned(A))
        examine(B,w,"edge update",regime)
        w=weight_step(B,w,floor,cap)
        examine(B,w,"weight update",regime)
        A=B

print("counts",dict(counts))
for regime,(lo,hi,A,w,tri,stage,L,H,M,D,P,scale) in best.items():
    I,J,Q,_=layout(len(w))
    sel=A[I,J]>0
    print(regime,stage,"certified R in billionths",
          (lo*10**9).__floor__(),(hi*10**9).__ceil__(),
          "n",int(sum(w)),"w",w.tolist(),"triangle",tri,
          "edges",list(zip(I[sel].tolist(),J[sel].tolist())),
          "maximum edges on four cells",int(A[I,J][Q].sum(axis=1).max()))
    print("scale, positive L,H, negative pairing,negative H, tr(A_blowup^2)",
          scale,L,H,M,D,P)
```
