```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, combinations
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from scipy.linalg import qr

P = [(p,(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)))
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
@lru_cache(maxsize=120000)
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
@lru_cache(maxsize=350000)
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

@lru_cache(None)
def schub(I,J,T):
    def part(S): return tuple(reversed([v-i for i,v in enumerate(S)]))
    l,m,n=map(part,(I,J,T))
    if any(x>y for x,y in zip(l,n)) or sum(l)+sum(m)!=sum(n): return 0
    cells=[(i,j) for i in range(len(n)) for j in range(n[i]-1,l[i]-1,-1)]
    grid={}; used=[0]*len(m)
    def visit(t):
        if t==len(cells): return 1
        i,j=cells[t]; s=0
        for v in range(grid.get((i-1,j),-1)+1,grid.get((i,j+1),len(m)-1)+1):
            if used[v]==m[v] or (v and used[v]==used[v-1]): continue
            used[v]+=1; grid[i,j]=v
            s+=visit(t+1)
            del grid[i,j]; used[v]-=1
            if s>=2: return 2
        return s
    return visit(0)

horn=[]
for k in (1,7,2,6,3,5,4):
    sets=list(combinations(range(8),k)); low=k*(k-1)//2
    for T in sets:
        for I in sets:
            if any(i>t for i,t in zip(I,T)): continue
            if any(sum(i<cut for i in I)!=sum(t<cut for t in T) for cut in (3,4,7)):
                continue
            Js=[J for J in sets if sum(J)-low==sum(T)-sum(I) and schub(I,J,T)==1]
            if Js:
                c=tuple(-int(i in T) for i in range(8))+tuple(
                    sum(i<cut for i in I)-sum(t<cut for t in T) for cut in (1,2,5,6))
                horn.append((c,Js))
def walls(mu):
    mp=mu+(0,)*(8-len(mu)); best={}
    for c,Js in horn:
        rhs=min(sum(mp[j] for j in J) for J in Js)
        best[c]=min(best.get(c,rhs),rhs)
    return np.array([c+(v,) for c,v in best.items()],dtype=np.int16)

def screen(mu,strict_rows):
    N,u=sum(mu),mu[0]; W=walls(mu); st=Counter()
    chunks=[]
    for d in range(1,u+1):
        for e in range(d,u+1):
            S=N-d-e
            for i in range(3,S//2+1):
                X,Y=blocks(u,i),blocks(u,S-i)
                if not X or not Y: continue
                mask=mat(X,Y,d,e,mu,1)==3
                if i==S-i:
                    mask=np.triu(mask); st['tested']+=len(X)*(len(X)+1)//2
                else: st['tested']+=mask.size
                xx,yy=np.nonzero(mask)
                if not len(xx): continue
                ix,rx=np.unique(xx,return_inverse=True)
                iy,ry=np.unique(yy,return_inverse=True)
                H2=mat(tuple(X[k] for k in ix),tuple(Y[k] for k in iy),d,e,mu,2)[rx,ry]
                bad=np.flatnonzero((H2!=5)&(H2!=6))
                if len(bad):
                    j=bad[0]
                    print("DISCREPANCY:",mu,X[xx[j]],Y[yy[j]],d,e,3,int(H2[j]),flush=True)
                    raise SystemExit
                st[5]+=int(np.count_nonzero(H2==5)); st[6]+=int(np.count_nonzero(H2==6))
                bx=np.asarray(X,dtype=np.int16)[xx]; by=np.asarray(Y,dtype=np.int16)[yy]
                R=np.ones((len(xx),14),dtype=np.int16)
                R[:,:3]=bx[:,:3]; R[:,3]=d; R[:,4:7]=by[:,:3]; R[:,7]=e
                R[:,8:10]=bx[:,3:]; R[:,10:12]=by[:,3:]; R[:,13]=H2
                chunks.append(R)
    if chunks:
        R=np.concatenate(chunks)
        for i in range(0,len(W),16):
            if not len(R): break
            Z=R[:,:13]@W[i:i+16].T
            assert np.min(Z)>=0
            R=R[np.all(Z>0,axis=1)]
        for row in R.tolist():
            strict_rows[len(mu)].append((tuple(row[:12])+mu[1:],row[13]))
        st['strict']+=len(R)
    return st

def normals(m):
    free=[(i,j) for i in range(7) for j in range(1,min(i+1,m))]
    D=len(free); Q=12+m-1; E=np.eye(D+Q,dtype=np.int64)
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

def certificate(A,B,p):
    b=B@p; n,D=A.shape; k=D-2
    if k<=0: return np.zeros(len(p),dtype=np.int64)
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
    assert sum(abs(int(v)) for v in w)*64<2**63
    if np.any(Y@A) or int(w@p)!=0: return None
    C=A[Y>0]
    if len(C)<k: return None
    _,_,ii=qr(C.T.astype(float),mode="economic",pivoting=True)
    F=C[ii[:k]]
    _,_,jj=qr(F.astype(float),mode="economic",pivoting=True)
    G=F[:,jj[:k]].copy()%1009
    for j in range(k):
        nz=np.flatnonzero(G[j:,j])
        if not len(nz): return None
        t=j+int(nz[0]); G[[j,t]]=G[[t,j]]
        v=pow(int(G[j,j]),-1,1009)
        G[j+1:]=(G[j+1:]-(G[j+1:,j:j+1]*v%1009)*G[j])%1009
    return w

start=monotonic(); total=Counter(); strict_rows=defaultdict(list); last=None
for u in range(3,9):
    sub=Counter()
    mus=sorted({(u,)*p+(v,)*q for p in range(1,7) for q in range(1,8-p)
                for v in range(1,u)},key=lambda m:(sum(m),m))
    for ix,mu in enumerate(mus):
        st=screen(mu,strict_rows); sub.update(st); total.update(st); last=(u,ix+1,len(mus),mu)
        if (ix+1)%35==0 or ix+1==len(mus) or monotonic()-start>232:
            print("u,completed,of",u,ix+1,len(mus),"subtotal",dict(sub),
                  "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>232: break
    if monotonic()-start>232: break
print("FULL DOUBLING",dict(total),"last",last,flush=True)
rng=np.random.default_rng(42); allstrict=Counter()
for m,rows in sorted(strict_rows.items()):
    A,B=normals(m)
    P0=np.array([p for p,h in rows]); H=np.array([h for p,h in rows])
    perm=rng.permutation(len(H)); P0=P0[perm]; H=H[perm]
    failed=[]; hist=Counter(); nc=0
    while len(H) and monotonic()-start<282:
        w=certificate(A,B,P0[0])
        if w is None:
            failed.append((P0[0].tolist(),int(H[0])))
            P0=P0[1:]; H=H[1:]; continue
        take=P0@w==0
        assert take[0]
        hist.update(map(int,H[take])); nc+=1
        H=H[~take]; P0=P0[~take]
    allstrict.update(hist)
    print("strict height",m,"certified",dict(hist),"hyperplanes",nc,
          "failed",len(failed),failed[:1],"unprocessed",len(H),flush=True)
print("STRICT ALL-SCALE",dict(allstrict),"seconds",round(monotonic()-start,1))
```
