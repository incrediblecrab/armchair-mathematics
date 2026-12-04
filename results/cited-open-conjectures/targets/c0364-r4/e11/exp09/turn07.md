```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, permutations
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# For the five-strip family, count the most dominant admissible content
# without capping. Print the two intermediate shapes and completion counts.
def root_counts(a,b):
    L=a+b+1
    end=(L,L,b+1,b+1)
    def step(s,d):
        hi=(end[0],)+tuple(min(x,y) for x,y in zip(end[1:],s))
        def rec(i,left,t):
            if i==4:
                if not left: yield t
                return
            for z in range(max(0,left-sum(hi[j]-s[j] for j in range(i+1,4))),
                           min(left,hi[i]-s[i])+1):
                yield from rec(i+1,left-z,t+(s[i]+z,))
        return rec(0,d,())
    out=[]
    for t in step((b,b,0,0),L):
        for v in step(t,L-1):
            h=sum(q==end for w in step(v,1) for x in step(w,1) for q in step(x,1))
            out.append((t,v,h))
    return out
for L in range(3,41):
    for a in range(1,L-1):
        assert sorted(x[2] for x in root_counts(a,L-1-a))==[2,3]
print("Five-strip root:",root_counts(1,1),"also checked every ordered a,b through L=40",
      flush=True)

# Regenerate rank-eight base hits. Split every wall recursively; do not
# assume anything about ranks 4 through 7 or rely on the boundary-slope bound.
perms=[(p,(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)))
       for p in permutations(range(3))]
@lru_cache(None)
def block(u,s):
    return tuple((x,y,z,g,h) for x in range(1,u+1) for y in range(1,u+1)
                 for z in [s-x-y] if 1<=z<=u
                 for g in range(max(0,y-x),min(y,2)+1)
                 for h in range(max(0,z-y),min(z,2)+1))
def terms(B,u,M):
    x,y,z,g,h=B
    n=(x+g+h,y+h,z); l=(g+h,h,0); C=Counter()
    for p,sg in perms:
        d=tuple(M*(n[i]-l[p[i]])+p[i]-i for i in range(3))
        if min(d)>=0 and max(d)<=M*u: C[tuple(sorted(d))]+=sg
    return {k:v for k,v in C.items() if v}
@lru_cache(None)
def design(u,s):
    X=block(u,s); rows=[terms(b,u,1) for b in X]
    keys=sorted(set().union(*rows)); ix={k:i for i,k in enumerate(keys)}
    A=np.zeros((len(X),len(keys)),np.int64)
    for i,C in enumerate(rows):
        for k,v in C.items(): A[i,ix[k]]=v
    return A,keys
@lru_cache(None)
def pred(sh,d):
    out=[]
    def f(i,left,t):
        if i==len(sh):
            if not left: out.append(tuple(x for x in t if x))
            return
        nxt=sh[i+1] if i+1<len(sh) else 0
        for z in range(max(0,left-nxt),min(left,sh[i]-nxt)+1):
            f(i+1,left-z,t+(sh[i]-z,))
    f(0,d,()); return out
@lru_cache(maxsize=300000)
def K(sh,r):
    if not sh: return int(not r)
    if len(sh)>len(r): return 0
    x=y=0
    for i,v in enumerate(sh):
        x+=v; y+=r[-1-i]
        if x<y: return 0
    if len(sh)==1: return 1
    return sum(K(t,r[:-1]) for t in pred(sh,r[-1]))
def source(mu):
    N,u=sum(mu),mu[0]; chunks=[]; tested=0
    for d in range(1,u+1):
        for e in range(d,u+1):
            S=N-d-e
            for i in range(3,S//2+1):
                X,Y=block(u,i),block(u,S-i)
                if not X or not Y: continue
                A,U=design(u,i); B,V=design(u,S-i)
                C=np.array([[K(mu,tuple(sorted(v for v in x+y+(d,e) if v)))
                             for y in V] for x in U],np.int64).reshape(len(U),len(V))
                assert 36*int(C.max(initial=0))<2**63
                mask=A@C@B.T==3
                if i==S-i:
                    tested+=len(X)*(len(X)+1)//2; mask=np.triu(mask)
                else: tested+=mask.size
                xx,yy=np.nonzero(mask)
                if not len(xx): continue
                b=np.asarray(X,dtype=np.int16)[xx]; c=np.asarray(Y,dtype=np.int16)[yy]
                R=np.zeros((len(xx),3,8),np.int16)
                g=np.full((len(xx),7),N,dtype=np.int16)
                g[:,:2]=b[:,3:]; g[:,4:6]=c[:,3:]
                R[:,0,:7]=np.cumsum(g[:,::-1],axis=1)[:,::-1]
                R[:,1,:len(mu)]=mu
                R[:,2,:3]=b[:,:3]; R[:,2,3]=d; R[:,2,4:7]=c[:,:3]; R[:,2,7]=e
                R[:,2]+=R[:,0]
                chunks.append(R)
    return tested,np.concatenate(chunks) if chunks else np.empty((0,3,8),np.int16)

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
@lru_cache(None)
def rules(n):
    out=[]
    for k in sorted(range(1,n),key=lambda j:(min(j,n-j),j)):
        L=list(combinations(range(n),k)); low=k*(k-1)//2
        for T in L:
            for I in L:
                if any(i>t for i,t in zip(I,T)): continue
                if n==8 and any(sum(i<cut for i in I)!=sum(t<cut for t in T)
                                for cut in (3,4,7)): continue
                Js=[J for J in L if sum(J)-low==sum(T)-sum(I) and schub(I,J,T)==1]
                if Js: out.append((I,Js,T))
    return out
@lru_cache(maxsize=240)
def wallgroups(mu):
    n=len(mu); out=[]
    for I,Js,T in rules(n):
        J=min(Js,key=lambda J:sum(mu[j] for j in J))
        out.append((I,J,T))
    batches=[]
    for off in range(0,len(out),12):
        W=out[off:off+12]
        A=np.array([[int(i in I) for I,J,T in W] for i in range(n)],dtype=np.int16)
        B=np.array([[int(i in T) for I,J,T in W] for i in range(n)],dtype=np.int16)
        c=np.array([sum(mu[j] for j in J) for I,J,T in W],dtype=np.int16)
        batches.append((W,A,B,c))
    return batches
def unique(R):
    R=np.ascontiguousarray(R)
    key=R.reshape(len(R),-1).view(np.dtype((np.void,2*R.shape[1]*R.shape[2]))).ravel()
    return R[np.unique(key,return_index=True)[1]]
def normalize(R):
    L,U,V=R[:,0],R[:,1],R[:,2]
    a=V-L-U[:,-1:]
    assert a.min()>=0 and a.max()<=8
    U-=U[:,-1:].copy()
    g=np.minimum(L[:,:-1]-L[:,1:],a[:,1:])
    L[:,-1]=0; L[:,:-1]=np.cumsum(g[:,::-1],axis=1)[:,::-1]
    V[:]=L+a
    return R
def split(R,mu,pending,leaves):
    n=len(mu)
    for W,A,B,c in wallgroups(mu):
        z=R[:,0]@A-R[:,2]@B+c
        assert z.min()>=0
        eq=z==0; hit=np.any(eq,axis=1)
        if not np.any(hit): continue
        H=R[hit]; first=np.argmax(eq[hit],axis=1)
        for t in np.unique(first):
            sub=H[first==t]; S=W[t]
            for sets in (S,tuple(tuple(i for i in range(n) if i not in s) for s in S)):
                k=len(sets[0])
                if k<=3: continue
                F=normalize(np.stack([sub[:,j,list(s)] for j,s in enumerate(sets)],axis=1))
                pending[k,tuple(map(int,F[0,1]))].append(F)
        R=R[~hit]
        if not len(R): return
    leaves[n].append(R)

# Ordinary concave hives. Each rhombus inequality is A_i h+B_i p >= 0,
# where p concatenates lambda, mu, nu, and h contains just interior heights.
@lru_cache(None)
def hive(n):
    pts=[(i,j) for i in range(n+1) for j in range(n+1-i)]
    interior=[(i,j) for i,j in pts if i*j and i+j<n]
    D=len(interior); E=np.eye(D+3*n,dtype=np.int64); H={}
    for i,j in pts:
        if j==0: H[i,j]=E[D:D+i].sum(0)
        elif i==0: H[i,j]=E[D+2*n:D+2*n+j].sum(0)
        elif i+j==n: H[i,j]=E[D:D+n+j].sum(0)
        else: H[i,j]=E[interior.index((i,j))]
    R=[]
    for (x,y),(v,w) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
        for i,j in pts:
            s=(i+x,j+y); t=(i+v,j+w); h=(s[0]+v,s[1]+w)
            if s in H and t in H and h in H: R.append(H[s]+H[t]-H[i,j]-H[h])
    assert len(R)==3*n*(n-1)//2
    R=np.asarray(R)
    return R[:,:D].copy(),R[:,D:].copy()
def modrank(C):
    G=C.copy()%1009; k=0
    for j in range(G.shape[1]):
        nz=np.flatnonzero(G[k:,j])
        if not len(nz): continue
        t=k+int(nz[0]); G[[k,t]]=G[[t,k]]
        G[k+1:]=(G[k+1:]-(G[k+1:,j:j+1]*pow(int(G[k,j]),-1,1009)%1009)*G[k])%1009
        k+=1
    return k
def cert(n,p):
    A,B=hive(n); b=B@p; m,D=A.shape
    T=csr_matrix(np.column_stack((-A,-b,np.eye(m))))
    opt=linprog(np.r_[np.zeros(D+1),-np.ones(m)],A_ub=T,b_ub=np.zeros(m),
                bounds=[(None,None)]*(D+1)+[(0,1)]*m,method="highs")
    if not opt.success: return None
    y=[Fraction(float(x)).limit_denominator(65536) for x in -opt.ineqlin.marginals]
    den=lcm(*(q.denominator for q in y))
    Y=[int(q*den) for q in y]
    if min(Y)<0 or sum(Y)*max(1,int(abs(A).max()),int(abs(B).max()))>=2**45: return None
    Y=np.array(Y,np.int64); w=Y@B
    assert sum(abs(int(v)) for v in w)*256<2**63
    if np.any(Y@A) or int(w@p)!=0: return None
    r=modrank(A[Y>0])
    if r<D-2: return None
    return w,D-r

start=monotonic(); total=Counter(); leaves=defaultdict(list)
for u in range(3,9):
    mus=sorted({(u,)*p+(v,)*q for p in range(1,7) for q in range(1,8-p)
                for v in range(1,u)},key=lambda m:(sum(m),m))
    for mu in mus:
        tested,R=source(mu)
        total.update(tested=tested,base3=len(R))
        pending=defaultdict(list)
        if len(R): split(R,mu+(0,)*(8-len(mu)),pending,leaves)
        for n in range(7,3,-1):
            for key in [key for key in pending if key[0]==n]:
                split(unique(np.concatenate(pending.pop(key))),key[1],pending,leaves)
        assert not pending
    print("regenerated through u",u,dict(total),"seconds",round(monotonic()-start,1),flush=True)
assert total==Counter(tested=255601760,base3=7478552)

for n in sorted(leaves,reverse=True):
    R=unique(np.concatenate(leaves.pop(n)))
    assert np.abs(R).max()<256
    masks=(R[:,:,:-1]==R[:,:,1:]).reshape(len(R),-1)@(1<<np.arange(3*(n-1),dtype=np.int32))
    ix=np.argsort(masks); masks=masks[ix]; R=R[ix].reshape(-1,3*n).astype(np.int64)
    classes=np.split(R,np.flatnonzero(np.diff(masks))+1)
    bank=[]; hist=Counter(); missing=Counter(); first=None
    for C in classes:
        while len(C):
            if monotonic()-start>282:
                missing["budget"]+=len(C); break
            c=next(((w,d) for w,d in bank if int(w@C[0])==0),None)
            if c is None:
                c=cert(n,C[0])
                if c is None:
                    if first is None: first=C[0].reshape(3,n).tolist()
                    missing["no certificate"]+=1; C=C[1:]; continue
                bank.append(c)
            w,d=c; take=C@w==0
            assert take[0]
            hist[d]+=int(take.sum())
            C=C[~take]
    print("rank",n,"distinct terminal triples",len(R),"verified dimension upper bounds",
          dict(hist),"certificates",len(bank),"missing",dict(missing),"first",first,
          "seconds",round(monotonic()-start,1),flush=True)
```
