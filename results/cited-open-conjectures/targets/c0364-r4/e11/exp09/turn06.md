```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, combinations
from time import monotonic
import numpy as np

# Independent all-scale audit of the wall hits: split only on coefficient-one
# Horn equalities. On each factor, repeated boundary slopes force equalities
# between neighboring hive entries in the difference of any two feasible hives.
P = [(p,(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)))
     for p in permutations(range(3))]
@lru_cache(None)
def blocks(u,s):
    return tuple((x,y,z,g,h) for x in range(1,u+1) for y in range(1,u+1)
                 for z in [s-x-y] if 1<=z<=u
                 for g in range(max(0,y-x),min(y,2)+1)
                 for h in range(max(0,z-y),min(z,2)+1))
@lru_cache(None)
def design(Bs,u):
    rows=[]
    for x,y,z,g,h in Bs:
        n=(x+g+h,y+h,z); l=(g+h,h,0); C=Counter()
        for p,sg in P:
            d=tuple(n[i]-l[p[i]]+p[i]-i for i in range(3))
            if min(d)>=0 and max(d)<=u: C[tuple(sorted(d))]+=sg
        rows.append({k:v for k,v in C.items() if v})
    keys=sorted(set().union(*rows)); ix={k:i for i,k in enumerate(keys)}
    A=np.zeros((len(Bs),len(keys)),np.int64)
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
                X,Y=blocks(u,i),blocks(u,S-i)
                if not X or not Y: continue
                A,U=design(X,u); B,V=design(Y,u)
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

# With axes forming a 60-degree angle: lambda runs (0,0)->(n,0),
# mu runs (n,0)->(0,n), nu runs (0,0)->(0,n). Slopes parallel to each
# boundary interlace. A run of s equal slopes forces s-k equal slopes on
# the kth parallel lattice line for k<s, hence zero difference on each edge.
@lru_cache(None)
def edges(n,side,mask):
    ids={(i,j):k+1 for k,(i,j) in enumerate(
        ( (i,j) for i in range(1,n) for j in range(1,n-i) ))}
    def id_(t,k):
        v=((t,k),(n-t-k,t),(k,t))[side]
        return ids.get(v,0)
    out=[]
    for k in range(1,n):
        for t in range(n-k):
            if ((mask>>t)&((1<<k)-1))==(1<<k)-1:
                out.append((id_(t,k),id_(t+1,k)))
    return out
tables={n:np.full(1<<(3*(n-1)),-1,dtype=np.int8) for n in range(4,9)}
def bound(n,key):
    t=n-1; mask=(1<<t)-1
    par=list(range(1+(n-1)*(n-2)//2))
    def root(x):
        while par[x]!=x:
            par[x]=par[par[x]]; x=par[x]
        return x
    for j in range(3):
        for x,y in edges(n,j,(key>>(j*t))&mask):
            par[root(x)]=root(y)
    return sum(x==v for x,v in enumerate(par))-1
def unresolved(R):
    n=R.shape[2]; bit=1<<np.arange(n-1,dtype=np.int32)
    w=(R[:,:,:-1]==R[:,:,1:])@bit
    key=w[:,0]+(w[:,1]<<(n-1))+(w[:,2]<<(2*(n-1)))
    tab=tables[n]
    for k in np.unique(key[tab[key]<0]): tab[k]=bound(n,int(k))
    return R[tab[key]>2]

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
    korder=sorted(range(1,n),key=lambda k:(min(k,n-k),k))
    out=[]
    for k in korder:
        L=list(combinations(range(n),k)); low=k*(k-1)//2
        for T in L:
            for I in L:
                if any(i>t for i,t in zip(I,T)): continue
                if n==8 and any(sum(i<cut for i in I)!=sum(t<cut for t in T)
                                for cut in (3,4,7)): continue
                Js=[J for J in L if sum(J)-low==sum(T)-sum(I) and schub(I,J,T)==1]
                if Js: out.append((I,Js,T))
    return out
@lru_cache(maxsize=1500)
def wallgroups(mu):
    n=len(mu); out=[]
    for I,Js,T in rules(n):
        J=min(Js,key=lambda J:sum(mu[j] for j in J))
        out.append((I,J,T))
    # For a batch with fixed mu, gather all needed subset sums via matrix products.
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
    keys=R.reshape(len(R),-1).view(np.dtype((np.void,2*R.shape[1]*R.shape[2]))).ravel()
    return R[np.unique(keys,return_index=True)[1]]
def normalize(R):
    L,U,V=R[:,0],R[:,1],R[:,2]
    # Remove determinant twists and clip separating gaps at the next row size.
    a=V-L-U[:,-1:]
    assert a.min()>=0 and a.max()<=8
    U-=U[:,-1:].copy()
    g=np.minimum(L[:,:-1]-L[:,1:],a[:,1:])
    L[:,-1]=0; L[:,:-1]=np.cumsum(g[:,::-1],axis=1)[:,::-1]
    V[:]=L+a
    return R

def split(R,mu,pending,stats,bad):
    n=len(mu); D=unresolved(R)
    stats['bound'+str(n)]+=len(R)-len(D)
    if not len(D): return
    for W,A,B,c in wallgroups(mu):
        z=D[:,0]@A-D[:,2]@B+c
        assert z.min()>=0
        eq=z==0; hit=np.any(eq,axis=1)
        if not np.any(hit): continue
        H=D[hit]; first=np.argmax(eq[hit],axis=1)
        stats['split'+str(n)]+=len(H)
        for t in np.unique(first):
            sub=H[first==t]
            I,J,T=W[t]
            for sets in ((I,J,T),tuple(tuple(i for i in range(n) if i not in s)
                                       for s in (I,J,T))):
                k=len(sets[0])
                if k<=3: continue
                F=np.stack([sub[:,j,list(s)] for j,s in enumerate(sets)],axis=1)
                F=normalize(F)
                childmu=tuple(map(int,F[0,1]))
                pending[k,childmu].append(F)
        D=D[~hit]
        if not len(D): break
    if len(D):
        stats['unresolved'+str(n)]+=len(D)
        bad.setdefault(n,D[0].tolist())

start=monotonic(); total=Counter(); bad={}; last=None
for u in range(3,9):
    sub=Counter()
    mus=sorted({(u,)*p+(v,)*q for p in range(1,7) for q in range(1,8-p)
                for v in range(1,u)},key=lambda m:(sum(m),m))
    for ix,mu in enumerate(mus):
        tested,R=source(mu)
        st=Counter(tested=tested,base3=len(R)); pending=defaultdict(list)
        if len(R): split(R,mu+(0,)*(8-len(mu)),pending,st,bad)
        for n in range(7,3,-1):
            for k,sm in [key for key in pending if key[0]==n]:
                D=unique(np.concatenate(pending.pop((k,sm))))
                split(D,sm,pending,st,bad)
        assert not pending
        total.update(st); sub.update(st); last=(u,ix+1,len(mus),mu)
        if ix+1==len(mus) or (ix+1)%50==0 or monotonic()-start>266:
            print("u,index",u,ix+1,"subtotal",dict(sub),"seconds",round(monotonic()-start,1),
                  "first unresolved",bad,flush=True)
        if monotonic()-start>266: break
    if monotonic()-start>266: break
print("TOTAL",dict(total),"last",last,"unresolved examples",bad,flush=True)
```
