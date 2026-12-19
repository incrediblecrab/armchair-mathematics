```python
from itertools import product, permutations
from collections import defaultdict, Counter
from functools import cache
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

def geom(n):
    adj = defaultdict(list)
    def tri(a,b,c):
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            adj[tuple(sorted((x,y)))].append(z)
    for i in range(n):
        for j in range(n-i):
            tri((i,j),(i+1,j),(i,j+1))
            if i+j+2 <= n:
                tri((i+1,j),(i,j+1),(i+1,j+1))
    return [(e,tuple(o)) for e,o in sorted(adj.items()) if len(o)==2]

G = geom(4)
edges = [e for e,o in G]
ix = {e:i for i,e in enumerate(edges)}
V = [(1,1),(1,2),(2,1)]
A = np.array([[int(v in e)-int(v in o) for v in V] for e,o in G])
moves = sorted(product(range(-3,4),repeat=3),key=lambda p:(sum(map(abs,p)),p))
D = np.maximum(0,-np.array(moves)@A.T)
stride = int(D.max())+1
def enc(d):
    return sum(((1<<int(t))-1)<<(stride*i) for i,t in enumerate(d))
def dec(x):
    return tuple(((x>>(stride*i))&((1<<stride)-1)).bit_count() for i in range(18))
def minimal(rows):
    a=[]
    for x in sorted(set(rows),key=lambda x:(x.bit_count(),x)):
        if not any((y&x)==y for y in a): a.append(x)
    return a
req=[[0],[],[],[]]
for row in D[1:]:
    x=enc(row)
    for j in (3,2,1): req[j]=minimal(req[j]+[x|y for y in req[j-1]])
four=sorted(map(dec,req[3]),key=lambda d:(sum(t>0 for t in d),sum(d),d))
assert len(four)==220
INF=10**6
eq=[defaultdict(int) for _ in edges]
gt=[defaultdict(int) for _ in edges]
for j,d in enumerate(four):
    for i,t in enumerate(d):
        eq[i][t]|=1<<j
        for c in range(t): gt[i][c]|=1<<j
def maximal(u,processed):
    once=twice=0
    finite=[(i,c) for i,c in enumerate(u) if c<INF]
    for i,c in finite:
        b=gt[i][c]; twice|=b&once; once|=b
    unique=processed&once&~twice
    return all(unique&eq[i][c+1] for i,c in finite)
boxes={(INF,)*18}
for j,d in enumerate(four):
    supp=[(i,t) for i,t in enumerate(d) if t]
    nxt=set()
    for u in boxes:
        if any(u[i]<t for i,t in supp):
            nxt.add(u); continue
        for i,t in supp:
            w=u[:i]+(t-1,)+u[i+1:]
            if w not in nxt and maximal(w,(1<<(j+1))-1): nxt.add(w)
    boxes=nxt
def perm(v,p):
    b=(*v,4-sum(v))
    return (b[p[0]],b[p[1]])
actions=[[ix[tuple(sorted(perm(v,p) for v in e))] for e in edges]
         for p in permutations(range(3))]
def canon(u):
    return min(tuple(u[i] for i in a) for a in actions)
ids=[]
for v in V:
    ds=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    h=[ix[tuple(sorted((v,(v[0]+x,v[1]+y))))] for x,y in ds]
    for i,j in permutations((0,2,4),2):
        ids.append((h[i],h[(j+3)%6],h[(i+3)%6],h[j]))
def tighten(u):
    a=list(u)
    while True:
        old=a[:]
        for x,y,z,w in ids:
            a[x]=min(a[x],a[z]+a[w]); a[y]=min(a[y],a[z]+a[w])
        if old==a: return canon(a)
tight=sorted({tighten(u) for u in {canon(u) for u in boxes}})
assert len(tight)==866

# Count rank-eight perturbations at the componentwise LEAST slack t
# allowing the three base solutions. Use a count at u as an additional
# independent check on every putative forced-five box.
fine=geom(8)
vi={v:i+1 for i,v in enumerate((i,j) for i in range(1,8) for j in range(1,8-i))}
n=len(vi)+1
slot={}
for s,(a,b) in enumerate(edges):
    p=tuple(2*x for x in a); q=tuple(x+y for x,y in zip(a,b)); r=tuple(2*x for x in b)
    slot[tuple(sorted((p,q)))]=slot[tuple(sorted((q,r)))]=s
R=np.array([[vi.get(v,0) for v in o+e] for e,o in fine])
slots=np.array([slot.get(e,18) for e,o in fine])
@cache
def double(u):
    caps=np.array((*u,0))[slots]
    a,b,c,d=R[caps!=INF].T
    caps=caps[caps!=INF]
    dst=np.concatenate((a*n+c,a*n+d,b*n+c,b*n+d))
    src=np.concatenate((d*n+b,c*n+b,d*n+a,c*n+a))
    rhs=np.tile(caps,4)
    B=10**8
    def dfs(M):
        while True:
            old=M.copy()
            z=M.ravel()[src]
            np.minimum.at(M.ravel(),dst,np.where(z<B,z+rhs,B))
            for k in range(n):
                x=M[:,k:k+1]; y=M[k:k+1,:]
                np.minimum(M,np.where((x<B)&(y<B),x+y,B),out=M)
                if np.any(np.diag(M)<0): return 0
            if np.array_equal(old,M): break
        w=M+M.T
        w=np.where((w>0)&(M<B)&(M.T<B),w,B)
        i,j=np.unravel_index(w.argmin(),w.shape)
        if w[i,j]==B:
            assert np.all(M[:,0]<B) and np.all(M[0,:]<B)
            h=M[:,0]
            return int(np.all(h[a]+h[b]-h[c]-h[d]<=caps))
        ans=0
        for x in range(-M[j,i],M[i,j]+1):
            N=M.copy(); N[i,j]=x; N[j,i]=-x
            ans+=dfs(N)
        return ans
    M=np.full((n,n),B,dtype=np.int64); np.fill_diagonal(M,0)
    return dfs(M)

verts=[(i,j) for i in range(5) for j in range(5-i)]
fixed={(0,0),(1,0),(0,1)}
free=[v for v in verts if v not in fixed]
S=np.array([[int(v in e)-int(v in o) for v in free] for e,o in G])
def anchor(u,t):
    f=np.array(u)<INF
    C=np.vstack((-S,S[f])); b=np.r_[-np.array(t),np.array(u)[f]]
    sol=linprog(np.zeros(len(free)),A_ub=C,b_ub=b,bounds=(None,None),method="highs")
    if sol.success:
        h=np.rint(sol.x).astype(np.int64)
        if not np.all(C@h<=b):
            r=milp(np.zeros(len(free)),integrality=np.ones(len(free)),
                   bounds=Bounds(-np.inf,np.inf),constraints=LinearConstraint(C,-np.inf,b))
            if not r.success: return "undecided",None
            h=np.rint(r.x).astype(np.int64)
        assert np.all(C@h<=b)
        return "integer",dict(zip(free,map(int,h))) | dict.fromkeys(fixed,0)
    assert sol.status==2
    dual=linprog(np.zeros(len(b)),A_eq=np.vstack((C.T,b)),
                 b_eq=np.r_[np.zeros(len(free)),-1],bounds=(0,None),method="highs")
    assert dual.success
    q=[Fraction(float(x)).limit_denominator(10**6) for x in dual.x]
    den=lcm(*(x.denominator for x in q))
    y=np.array([int(x*den) for x in q],dtype=object)
    assert min(y)>=0 and np.all(y@C==0) and y@b<0
    labels=[("lower",i) for i in range(18)]+[("upper",int(i)) for i in np.flatnonzero(f)]
    return "infeasible",([(labels[i],int(y[i])) for i in range(len(y)) if y[i]],int(y@b))

def triple(H):
    a=[H[i+1,0]-H[i,0] for i in range(4)]
    b=[H[3-i,i+1]-H[4-i,i] for i in range(4)]
    c=[H[0,i+1]-H[0,i] for i in range(4)]
    a0,b0=a[-1],b[-1]
    a=[x-a0 for x in a]; b=[x-b0 for x in b]; c=[x-a0-b0 for x in c]
    if sum(a)<sum(b): a,b=b,a
    # Determinant shift of the first factor, retained under part repetition.
    k=max(0,8-c[0]); a=[x+k for x in a]; c=[x+k for x in c]
    assert all(min(p)>=0 and p==sorted(p,reverse=True) for p in (a,b,c))
    def conj(p): return tuple(sum(x>=i for x in p) for i in range(1,p[0]+1))
    return tuple(map(conj,(a,b,c)))

histo=Counter(); basehist=Counter(); controls={}
for i,u in enumerate(tight):
    ds=D[np.all(D<=u,axis=1)]
    basehist[len(ds)]+=1
    if len(ds)!=3: continue
    t=tuple(map(int,ds.max(axis=0)))
    c2=double(canon(t))
    status,w=anchor(u,t)
    histo[c2,status]+=1
    if c2==5:
        assert double(u)==5
        print("forced-five id / upper (-1=infinity) / necessary lower / status:",
              i,tuple(-1 if x==INF else x for x in u),t,status)
        if status=="infeasible": print("exact Farkas certificate (bound index, weight), contradiction:",w)
    if status=="integer":
        T=triple(w)
        key=(sum(T[1]),sum(T[2]),T)
        if c2 not in controls or key<controls[c2][0]: controls[c2]=(key,T)
assert basehist=={1:76,2:30,3:760}
print("box counts by minimum doubled count and exact anchor status:",dict(histo),flush=True)

def lr(lam,mu,nu):
    lam=lam+(0,)*(len(nu)-len(lam))
    assert len(lam)==len(nu) and all(a<=c for a,c in zip(lam,nu))
    cells=[(r,j) for r,c in enumerate(nu) for j in range(c-1,lam[r]-1,-1)]
    assert len(cells)==sum(mu)
    idx={v:i for i,v in enumerate(cells)}
    nb=[(idx.get((r-1,j),-1),idx.get((r,j+1),-1),min(r,len(mu)-1)) for r,j in cells]
    val=[0]*len(cells); used=[0]*len(mu)
    def visit(i):
        if i==len(cells): return 1
        above,right,hi=nb[i]
        lo=val[above]+1 if above>=0 else 0
        if right>=0: hi=min(hi,val[right])
        ans=0
        for x in range(lo,hi+1):
            if used[x]==mu[x] or (x and used[x]==used[x-1]): continue
            used[x]+=1; val[i]=x
            ans+=visit(i+1); used[x]-=1
        return ans
    return visit(0)

for c2,(_,T) in sorted(controls.items()):
    counts=tuple(lr(*(tuple(m*x for x in p) for p in T)) for m in (1,2,3))
    print("actual width-four control / direct LR counts:",T,counts)
    assert counts==(3,c2,{5:7,6:10}[c2])
```
