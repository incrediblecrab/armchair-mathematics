```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np

# First exclude gap patterns on which a genuine Horn inequality cannot be strict.
def lr2(a,b,c):
    if any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    used=[0]*len(b)
    tab={}
    def rec(k):
        if k==len(cells): return 1
        i,j=cells[k]
        ans=0
        for t in range(tab.get((i-1,j),-1)+1,min(i,tab.get((i,j+1),i))+1):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1
            tab[i,j]=t
            ans+=rec(k+1)
            used[t]-=1
            if ans>=2: break
        tab.pop((i,j),None)
        return min(2,ans)
    return rec(0)

horn=[]
for r in range(1,8):
    ss=list(combinations(range(8),r))
    a=[tuple(reversed([x-i for i,x in enumerate(I)])) for I in ss]
    w=[sum(x) for x in a]
    f=[tuple(8*sum(k<j for k in I)-r*j for j in range(1,8)) for I in ss]
    for i,j,k in combinations_with_replacement(range(len(ss)),3):
        if w[i]+w[j]+w[k]!=r*(8-r): continue
        dual=tuple(8-r-z for z in reversed(a[k]))
        if lr2(a[i],a[j],dual)==1:
            horn.extend(tuple(f[t] for t in v) for v in set(permutations((i,j,k))))
H=(1<<len(horn))-1
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
F=np.array(horn,dtype=np.int16)
nonpos=[]
for s in range(3):
    pos=[pack(F[:,s,i]>0) for i in range(7)]
    a=[H]
    for v in pos: a.extend([x&~v for x in a])
    nonpos.append(a)
print("Genuine Horn inequalities by direct LR tableaux:",len(horn),flush=True)

P=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:k for k,p in enumerate(P)}
inside=[k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
dirs=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
edges=[]
R=[]
for k,(i,j) in enumerate(P):
    star=[ix.get((i+x,j+y)) for x,y in dirs]
    for a in range(3):
        q,u,v=star[a],star[a-1],star[a+1]
        if None not in (q,u,v):
            row=np.zeros(45,dtype=np.int64)
            row[[k,q]]=1
            row[[u,v]]=-1
            edges.append((k,q))
            R.append(row)
R=np.array(R)
D=R[:,inside]
ei={frozenset(e):k for k,e in enumerate(edges)}
def rot(p,s):
    i,j=p
    for _ in range(s): i,j=8-i-j,i
    return i,j
stars=[]
for k in inside:
    i,j=P[k]
    sp=[ei[frozenset((k,ix[i+x,j+y]))] for x,y in dirs]
    assert not np.any(np.array(dirs).T@R[sp])
    stars.append((sum(1<<l for l in sp),[sum(1<<sp[i] for i in c) for c in
        ((0,3),(1,4),(2,5),(0,2,4),(1,3,5))]))
walls=[[sum(1<<l for l,e in enumerate(edges) if ix[rot((j,0),s)] in e)
        for j in range(1,8)] for s in range(3)]
absent=[[sum(t for j,t in enumerate(w) if not m>>j&1) for m in range(128)]
        for w in walls]
ALL=(1<<84)-1
def close(q):
    u=ALL&~(absent[0][q[0]]|absent[1][q[1]]|absent[2][q[2]])
    while True:
        old=u
        for st,cs in stars:
            v=u&st
            if not v or v==st: continue
            t=0
            for c in cs:
                if c&v==c: t|=c
            u&=~(v^t)
        if u==old: return u
def bits(m):
    while m:
        lo=m&-m
        yield lo.bit_length()-1
        m-=lo
def cost(m):
    b=[0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
r2=[sum(1<<int(i) for i in np.flatnonzero(r)) for r in R]
@lru_cache(maxsize=16384)
def geom(u):
    rows=list(bits(ALL^u))
    E=D[rows].copy()
    B=np.eye(21,dtype=np.int64)
    while E.size and np.any(E):
        rr,cc=np.where(abs(E)==1)
        if not len(rr): return None
        i,j=int(rr[0]),int(cc[0])
        r=E[i]*E[i,j]
        keep=np.arange(E.shape[1])!=j
        B=B[:,keep]-B[:,j,None]*r[None,keep]
        E=E[:,keep]-E[:,j,None]*r[None,keep]
        assert max(abs(E).max(initial=0),abs(B).max(initial=0))<10000
    A=D@B
    assert not np.any(A[rows])
    piv={}
    for i in rows:
        v=r2[i]
        while v:
            k=v.bit_length()
            if k not in piv:
                piv[k]=v
                break
            v^=piv[k]
    # Remove three affine functions on the hive triangle. The rank mod 2
    # is a lower bound for rational rank, so this projection bound is safe.
    bd_rank_upper=42-len(piv)-B.shape[1]
    N=tuple(sorted({tuple(map(int,r)) for r in A if np.any(r)}))
    return A.shape[1],bd_rank_upper,N

@lru_cache(None)
def triples(k):
    return np.array(list(combinations(range(k),3)),dtype=int)
grid=np.array(list(product(range(-2,3),repeat=4)),dtype=np.int64)
grid=grid[(grid!=0).any(axis=1)]
@lru_cache(maxsize=16384)
def four(N):
    A=np.array(N,dtype=np.int64)
    U=np.unique(A*np.sign(A[np.arange(len(A)),np.argmax(A!=0,axis=1)])[:,None],axis=0)
    X=U[triples(len(U))]
    a,b,c=X[:,0],X[:,1],X[:,2]
    def det(i,j,k):
        return (a[:,i]*(b[:,j]*c[:,k]-b[:,k]*c[:,j])-
                a[:,j]*(b[:,i]*c[:,k]-b[:,k]*c[:,i])+
                a[:,k]*(b[:,i]*c[:,j]-b[:,j]*c[:,i]))
    V=np.stack([det(1,2,3),-det(0,2,3),det(0,1,3),-det(0,1,2)],axis=1)
    g=np.gcd.reduce(abs(V),axis=1)
    V=V[g>0]//g[g>0,None]
    V=np.unique(np.vstack((V,-V)),axis=0)
    Y=V@A.T
    bad=(Y.min(axis=1)<-1)
    if not bad.any(): return "all rays unit-safe"
    moves=np.unique(np.vstack((V[~bad],grid)),axis=0)
    mv=moves@A.T
    mv=mv[mv.min(axis=1)>=-1]
    forb=[pack(mv[:,j]<0) for j in range(len(A))]
    base=(1<<len(mv))-1
    allN=(1<<len(A))-1
    @lru_cache(None)
    def enough(neg):
        v=base
        for j in bits(allN^neg):
            v&=~forb[j]
            if v.bit_count()<3: return False
        return True
    neg=[pack(v<0) for v in Y[bad]]
    pos=[pack(v>0) for v in Y[bad]]
    # A full-dimensional chamber has four independent extreme rays. If it
    # doesn't already give three safe moves, it contains two distinct bad
    # extreme rays. The hyperplanes containing both have rank at most two.
    @lru_cache(None)
    def completions(z):
        ii=list(bits(z))
        if not ii: return (0,)
        T=A[ii]
        x=next(j for j in range(4) if T[0,j])
        y=next((j for j in range(4) if np.any(T[:,x]*T[0,j]!=T[:,j]*T[0,x])),None)
        if y is None:
            signs=[T[:,x]<0,T[:,x]>0]
        else:
            t=T[:,[x,y]]
            signs=[]
            for e in t:
                w=t[:,0]*e[1]-t[:,1]*e[0]
                v=t@e
                for sign in (-1,1):
                    for side in (-1,1):
                        signs.append((sign*w<0)|((w==0)&(side*v<0)))
        return tuple({sum(1<<ii[j] for j in np.flatnonzero(s)) for s in signs})
    pair=False
    for i,n1 in enumerate(neg):
        p1=pos[i]
        for j in range(i):
            if (n1&pos[j]) or (p1&neg[j]): continue
            pair=True
            n=n1|neg[j]
            if enough(n): continue
            z=allN&~(n|p1|pos[j])
            if any(not enough(n|ext) for ext in completions(z)):
                return "needs actual anchor constraints"
    return "chamber four-hive cuts" if pair else "no compatible bad pair"

@lru_cache(None)
def two(N):
    A=np.array(N,dtype=np.int64)
    V=np.array(list(product(range(-5,6),repeat=2)),dtype=np.int64)
    return int(((V@A.T).min(axis=1)>=-1).sum())-1

for d in (4,2):
    start=time.monotonic()
    stats=Counter()
    dimstats=Counter()
    residual=[]
    for p in combinations_with_replacement(range(128),3):
        if sum(C[i] for i in p)!=21-d or p>tuple(sorted(rev[i] for i in p)): continue
        stats["block-cost stratum"]+=1
        if nonpos[0][p[0]]&nonpos[1][p[1]]&nonpos[2][p[2]]:
            stats["excluded by a single Horn inequality"]+=1
            continue
        qs=[p] if len(set(p))<3 else [p,(p[0],p[2],p[1])]
        geo=[geom(close(q)) for q in qs]
        gs=[g for g in geo if g is not None]
        if any(g[1]<sum(m.bit_count() for m in p) for g in gs):
            stats["excluded by gap projection rank"]+=1
            continue
        dimstats[min((g[0] for g in gs),default=-1)]+=1
        Ns=[g[2] for g in gs if g[0]==d]
        if not Ns: continue
        if d==2:
            ok=any(two(N)>=3 for N in Ns)
            label="interior four-hive cut" if ok else "needs actual anchor constraints"
        else:
            label="needs actual anchor constraints"
            for N in Ns:
                label=four(N)
                if label!="needs actual anchor constraints": break
        stats[label]+=1
        if label=="needs actual anchor constraints": residual.append(p)
    print("stratum",d,dict(stats),"remaining cap dimensions",dict(dimstats),
          "first residuals",residual[:12],"seconds",round(time.monotonic()-start,1),flush=True)
```
