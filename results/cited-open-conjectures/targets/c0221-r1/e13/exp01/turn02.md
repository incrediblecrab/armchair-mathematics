```python
from pathlib import Path
import sys
work=Path("/tmp/g35-three-y53bqe0z")
sys.path.insert(0,str(work))
(work/"flags.py").write_text(r'''
from sector import *
from itertools import combinations
from collections import defaultdict, Counter

# A factor [i1,...,ih] is the minor on the first h rows.
cols=[v for h in (3,2,1) for v in combinations(range(6),h)]
cid={v:i for i,v in enumerate(cols)}
ok=[[all(x<=y for x,y in zip(a,b)) for b in cols] for a in cols]
@lru_cache(None)
def tabs(lam,a):
    if not a: return ((),) if lam==(0,0,0) else ()
    v=len(a)-1
    out=[]
    for mu in strips(lam,a[-1]):
        for t in tabs(mu,a[:-1]):
            l=list(t)+[-1]*(lam[0]-mu[0])
            for i in range(3):
                for j in range(mu[i],lam[i]):
                    l[j]=cid[(() if l[j]==-1 else cols[l[j]])+(v,)]
            out.append(tuple(l))
    return tuple(out)

@lru_cache(None)
def detterms(a):
    return tuple((v,(-1)**sum(v[i]>v[j] for i in range(len(v)) for j in range(i+1,len(v))))
                 for v in permutations(cols[a]))
@lru_cache(None)
def pairpoly(a,b):
    d=defaultdict(int)
    for x,s in detterms(a):
        for y,t in detterms(b):
            key=tuple(tuple(sorted((x[i],y[i]))) if i<len(y) else (x[i],) for i in range(len(x)))
            d[key]+=s*t
    return {k:v for k,v in d.items() if v}
@lru_cache(None)
def straighten2(a,b):
    # Lexicographically smallest sorted rows are the diagonal leading monomial.
    f=pairpoly(a,b).copy()
    out=[]
    while f:
        m=min(f)
        s=f[m]
        x=cid[tuple(row[0] for row in m)]
        y=cid[tuple(row[1] for row in m if len(row)>1)]
        assert ok[x][y] and x<a
        out.append((x,y,s))
        for k,v in pairpoly(x,y).items():
            f[k]=f.get(k,0)-s*v
            if f[k]==0: del f[k]
    return tuple(out)
@lru_cache(maxsize=90000)
def straight(t):
    for i,(a,b) in enumerate(zip(t,t[1:])):
        if not ok[a][b]:
            d=defaultdict(int)
            for x,y,v in straighten2(a,b):
                u=tuple(sorted(t[:i]+(x,y)+t[i+2:]))
                for key,w in straight(u):
                    d[key]+=v*w
            return tuple((key,w) for key,w in d.items() if w)
    return ((t,1),)

@lru_cache(None)
def relabel(mapping):
    res=[]
    for a in cols:
        v=tuple(mapping[i] for i in a)
        if len(set(v))!=len(v):
            res.append((-1,0))
        else:
            e=sum(v[i]>v[j] for i in range(len(v)) for j in range(i+1,len(v)))
            res.append((cid[tuple(sorted(v))],(-1)**e))
    return res
def transform(t,mp):
    l=[]
    s=1
    for a in t:
        b,w=mp[a]
        if not w: return (),0
        l.append(b)
        s*=w
    return tuple(sorted(l)),s
def matrices(lam):
    # Keep one representative for each orbit of target column contents.
    # Sum signed translates on that representative, retaining stabilizers.
    target=[(a,t) for a in reps(0) for t in tabs(lam,a)]
    idx={key:i for i,key in enumerate(target)}
    source=[(k,b,t) for k in range(1,5) for b in reps(k) for t in tabs(lam,b+(3*k,))]
    C=np.zeros((2,len(target),len(source)),dtype=np.int64)
    L=np.zeros_like(C)
    plans={}
    for col,(k,b,t) in enumerate(source):
        if (k,b) not in plans:
            plan=[]
            for j in range(5):
                h=tuple(x+3*k*(i==j) for i,x in enumerate(b))
                a=min(perm(h,g) for g in group)
                for ig,g in enumerate(group):
                    if perm(h,g)==a:
                        plan.append((a,relabel(g+(g[j],)),ig,b[j]))
            plans[k,b]=plan
        for a,mp,ig,n in plans[k,b]:
            u,s=transform(t,mp)
            if not s: continue
            for key,w in straight(u):
                row=idx[a,key]
                v=w*s*sign(ig,1)
                z=v*(-1 if ig&2 else 1)
                C[0,row,col]+=v
                C[1,row,col]+=z
                L[0,row,col]+=n*v
                L[1,row,col]+=n*z
    return C,L,target,source

def rankmod(A, p=P):
    M=A.copy()%p
    r=0
    for j in range(M.shape[1]):
        ii=np.flatnonzero(M[r:,j])
        if not len(ii): continue
        i=r+ii[0]
        M[[r,i],j:]=M[[i,r],j:]
        jj=r+1+np.flatnonzero(M[r+1:,j])
        if len(jj):
            f=(M[jj,j]*pow(int(M[r,j]),-1,p))%p
            M[jj,j:]=(M[jj,j:]-f[:,None]*M[r,j:])%p
        r+=1
        if r==len(M): break
    return r
def trial(lam):
    C,L,target,source=matrices(lam)
    ans=[]
    for i,s in enumerate((1,-1)):
        d=dim(0,s,lam)
        r=rankmod(C[i])
        assert r<=d
        rs=(r,)+tuple(rankmod(C[i]+q*L[i]) for q in (1,7)) if r<d else (r,)
        ans.append((d,rs))
    return ans
''')
from flags import *
import time
for lam in (shapes[0],shapes[1],shapes[-1]):
    t=time.monotonic()
    print(lam,trial(lam),"seconds",round(time.monotonic()-t,2),flush=True)
```
