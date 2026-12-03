```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import defaultdict
import time
import numpy as np

P = 65537
rho = (0,0,1,2,1)
G = ((0,1,2,3,4),(1,0,2,3,4),(0,1,4,3,2),(1,0,4,3,2))
shapes = [(16-b-c,b,c) for c in range(1,6) for b in range(c,(16-c)//2+1)]
dims = [(51,54),(122,115),(190,178),(228,215),(226,214),(180,171),(99,96),
        (82,68),(168,145),(211,194),(210,188),(148,140),(57,51),(91,86),
        (142,135),(138,134),(85,81),(55,52),(62,58),(25,23),(13,14)]

@lru_cache(None)
def comps(n,r):
    if r==1: return ((n,),)
    return tuple((i,)+u for i in range(n+1) for u in comps(n-i,r-1))
def perm(b,g): return tuple(b[i] for i in g)
@lru_cache(None)
def reps(k):
    bs=[tuple(x+3*y for x,y in zip(rho,u)) for u in comps(4-k,5)]
    return [b for b in bs if b==min(perm(b,g) for g in G)]

cols=[v for h in (3,2,1) for v in combinations(range(6),h)]
cid={v:i for i,v in enumerate(cols)}
ok=[[all(x<=y for x,y in zip(a,b)) for b in cols] for a in cols]
@lru_cache(None)
def strips(lam,n):
    a,b,c=lam
    return tuple((a-i,b-j,c-(n-i-j)) for i in range(min(n,a-b)+1)
                 for j in range(min(n-i,b-c)+1) if 0<=n-i-j<=c)
@lru_cache(None)
def tabs(lam,b):
    if not b: return ((),) if lam==(0,0,0) else ()
    v=len(b)-1
    out=[]
    for mu in strips(lam,b[-1]):
        for t in tabs(mu,b[:-1]):
            l=list(t)+[-1]*(lam[0]-mu[0])
            for i in range(3):
                for j in range(mu[i],lam[i]):
                    l[j]=cid[(() if l[j]==-1 else cols[l[j]])+(v,)]
            out.append(tuple(l))
    return tuple(out)
def sgn(v):
    return (-1)**sum(v[i]>v[j] for i in range(len(v)) for j in range(i+1,len(v)))
@lru_cache(None)
def terms(a): return [(p,sgn(p)) for p in permutations(cols[a])]
@lru_cache(None)
def product(a,b):
    f=defaultdict(int)
    for x,s in terms(a):
        for y,t in terms(b):
            m=tuple(tuple(sorted((x[i],y[i]))) if i<len(y) else (x[i],)
                    for i in range(len(x)))
            f[m]+=s*t
    return {m:s for m,s in f.items() if s}
@lru_cache(None)
def pair(a,b):
    f=product(a,b).copy()
    out=[]
    while f:
        m=min(f)
        s=f[m]
        x=cid[tuple(row[0] for row in m)]
        y=cid[tuple(row[1] for row in m if len(row)>1)]
        assert ok[x][y] and x<a,(a,b,x,y)
        out.append((x,y,s))
        for key,w in product(x,y).items():
            f[key]=f.get(key,0)-s*w
            if not f[key]: del f[key]
    return tuple(out)
@lru_cache(maxsize=90000)
def straight(t):
    for i,(a,b) in enumerate(zip(t,t[1:])):
        if not ok[a][b]:
            v=defaultdict(int)
            for x,y,s in pair(a,b):
                u=tuple(sorted(t[:i]+(x,y)+t[i+2:]))
                for key,w in straight(u): v[key]+=s*w
            return tuple((key,w) for key,w in v.items() if w)
    return ((t,1),)
@lru_cache(None)
def relabel(mp):
    out=[]
    for a in cols:
        v=tuple(mp[i] for i in a)
        out.append((cid[tuple(sorted(v))],sgn(v)) if len(set(v))==len(v) else (-1,0))
    return out
def transform(t,mp):
    l=[]
    s=1
    for a in t:
        b,w=mp[a]
        if not w: return (),0
        l.append(b)
        s*=w
    return tuple(sorted(l)),s
@lru_cache(None)
def plan(k,b):
    out=[]
    for j in range(5):
        h=tuple(x+3*k*(i==j) for i,x in enumerate(b))
        a=min(perm(h,g) for g in G)
        for ig,g in enumerate(G):
            if perm(h,g)==a:
                out.append((a,relabel(g+(g[j],)),(-1 if ig&1 else 1),
                            (-1 if ig&2 else 1),b[j]))
    return out
def matrices(lam):
    target=[(b,t) for b in reps(0) for t in tabs(lam,b)]
    idx={key:i for i,key in enumerate(target)}
    source=[(k,b,t) for k in range(1,5) for b in reps(k) for t in tabs(lam,b+(3*k,))]
    C=np.zeros((2,len(target),len(source)),dtype=np.int64)
    L=np.zeros_like(C)
    for col,(k,b,t) in enumerate(source):
        for a,mp,odd,swap,n in plan(k,b):
            u,s=transform(t,mp)
            if not s: continue
            for key,w in straight(u):
                row=idx[a,key]
                v=w*s*odd
                C[0,row,col]+=v
                C[1,row,col]+=v*swap
                L[0,row,col]+=v*n
                L[1,row,col]+=v*n*swap
    return C,L
def rankmod(A):
    M=A%P
    r=0
    for j in range(M.shape[1]):
        ii=np.flatnonzero(M[r:,j])
        if not len(ii): continue
        i=r+ii[0]
        if i!=r: M[[r,i],j:]=M[[i,r],j:]
        jj=r+1+np.flatnonzero(M[r+1:,j])
        if len(jj):
            f=(M[jj,j]*pow(int(M[r,j]),-1,P))%P
            M[jj,j:]=(M[jj,j:]-f[:,None]*M[r,j:])%P
        r+=1
        if r==len(M): break
    return r
start=time.monotonic()
print("shape : (target, ranks at 0[,1,7]) for (35) plus, minus",flush=True)
for lam,ds in zip(shapes,dims):
    C,L=matrices(lam)
    result=[]
    for i,d in enumerate(ds):
        r=rankmod(C[i])
        assert r<=d
        rs=[r] if r==d else [r]+[rankmod(C[i]+q*L[i]) for q in (1,7)]
        result.append((d,rs))
    print(lam,result,round(time.monotonic()-start,1),flush=True)
```
