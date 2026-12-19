```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, prod
from hashlib import sha256
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

@lru_cache(None)
def parts(n, cap=16):
    return ((),) if not n else tuple((a,)+q for a in range(min(n,cap),0,-1)
                                    for q in parts(n-a,a))

def weak(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for d in weak(n-i,k-1):
                yield (i,)+d

def branch(lens):
    k=sum(lens); m=16-k
    B=[(d,p) for n in range(m+1) for d in weak(n,k) for p in parts(m-n)]
    di={b:i for i,b in enumerate(B)}
    S=list(permutations(range(k))); si={s:i for i,s in enumerate(S)}
    K=[]
    for shifts in product(*(range(v) for v in lens)):
        r=[]
        for l,a in zip(lens,shifts):
            j=len(r); r.extend(j+(i+a)%l for i in range(l))
        K.append((r,[r.index(i) for i in range(k)]))
    sm=np.array([[si[tuple(r[s[i]] for i in u)] for s in S] for r,u in K])
    dm=np.array([[di[(tuple(d[i] for i in u),p)] for d,p in B] for r,u in K],np.int32)
    rep=sm.min(0)
    torep=[np.flatnonzero(sm[:,h]==rep[h]).tolist() for h in range(len(S))]
    stab={int(h):np.flatnonzero(sm[:,h]==h) for h in np.unique(rep)}
    base=np.array([factorial(m)//prod(l**v*factorial(v) for l,v in Counter(p).items())
                   for d,p in B],np.int64)
    par=np.array([(m-len(p))%2 for d,p in B])
    @lru_cache(None)
    def key(h,b):
        return int(rep[h]), min(int(dm[a,b]) for a in torep[h])
    @lru_cache(None)
    def size(f):
        h,b=f
        return int(base[b])*len(K)//sum(int(dm[a,b])==b for a in stab[h])
    v=di[((0,)*k,(1,)*m)]
    c=[]
    for l in lens:
        j=len(c); c.extend(j+(i+1)%l for i in range(l))
    pins={key(0,v),key(si[tuple(c)],v)}
    sw=list(combinations(range(k),2))
    def swap(s,i,j):
        t=list(s); t[i],t[j]=t[j],t[i]; return tuple(t)
    sn=[[h]+[si[swap(s,i,j)] for i,j in sw] for h,s in enumerate(S)]
    @lru_cache(None)
    def moves(b):
        d,p=B[b]; f=Counter()
        def add(d,p,s,w):
            f[s,di[(tuple(d),tuple(sorted(p,reverse=True)))]]+=w
        for i,g in enumerate(d):
            for a in range(1,g+1):
                e=list(d); e[i]-=a; add(e,p+(a,),0,g+1-a)
            for l,num in Counter(p).items():
                e=list(d); e[i]+=l; q=list(p); q.remove(l)
                add(e,q,0,(g+1)*l*num)
        for t,(i,j) in enumerate(sw,1):
            for a in range(d[i]+1):
                for b in range(d[j]+1):
                    e=list(d); e[i]=a+d[j]-b; e[j]=b+d[i]-a
                    add(e,p,t,1)
        for i,l in enumerate(p):
            for a in range(1,l//2+1):
                add(d,p[:i]+p[i+1:]+(a,l-a),0,l if 2*a!=l else l//2)
            for j in range(i):
                add(d,p[:j]+p[j+1:i]+p[i+1:]+(l+p[j],),0,l*p[j])
        assert sum(f.values())==120
        return [(s,u,w) for (s,u),w in f.items()]
    @lru_cache(None)
    def nbr(f):
        h,b=f; a=Counter()
        for s,u,w in moves(b):
            a[key(sn[h][s],u)]+=w
        return a
    bad={f for u in pins for d in nbr(u) for f in nbr(d)}-pins
    assert len(bad)==(46 if k==5 else 86)
    odd=[]
    for h,st in stab.items():
        s=S[h]
        sign=sum(x>y for i,x in enumerate(s) for y in s[i+1:])%2
        for b in np.flatnonzero((par!=sign)&(base<=2000)&
                                (dm[st].min(0)==np.arange(len(B)))):
            d=(h,int(b))
            if size(d)<=2000: odd.append(d)
    odd.sort(key=lambda d:(size(d),d))
    rows=[]
    for d in odd:
        a={}
        for f,w in nbr(d).items():
            a[f],r=divmod(size(d)*w,size(f))
            assert r==0 and 1<=a[f]<=120
        assert sum(size(f)*w for f,w in a.items())==120*size(d)
        rows.append(a)

    for cap in (120,2000):
        n=sum(size(d)<=cap for d in odd)
        rr=rows[:n]
        cells=sorted({f for a in rr for f in a}-bad-pins)
        fi={f:j for j,f in enumerate(cells)}
        rhs=np.array([size(d)-sum(a.get(f,0) for f in pins) for d,a in zip(odd,rr)],np.int64)
        ub=np.array([size(f) for f in cells],np.int64)
        r=[]; c=[]; w=[]
        for i,a in enumerate(rr):
            for f,t in a.items():
                if f not in fi: continue
                j=fi[f]; ub[j]=min(ub[j],rhs[i]//t)
                r.append(i); c.append(j); w.append(t)
        M=coo_matrix((np.array(w,np.int64),(r,c)),shape=(n,len(cells))).tocsr()
        degree=np.bincount(c,minlength=len(cells))
        private={}
        redundant=set()
        for i in range(n):
            lo,hi=M.indptr[i:i+2]
            js=M.indices[lo:hi]; ws=M.data[lo:hi]
            leaves=js[degree[js]==1]
            candidates=js[(degree[js]==1)&(ws==1)&(ub[js]>=rhs[i])]
            if len(candidates):
                private[i]=int(candidates[0])
                redundant.update(leaves.tolist())
        # A private unit column can absorb any nonnegative residual in its row.
        # All other columns touching only rows with such absorbers can be zero.
        eq=[i for i in range(n) if i not in private and rhs[i]]
        used=set(M[eq].indices.tolist()) if eq else set()
        cols=sorted(j for j in used-redundant if ub[j]>0)
        x=np.zeros(len(cells),np.int64)
        status="private-column construction"
        if cols and eq:
            lo=np.zeros(n); lo[eq]=rhs[eq]
            res=milp(np.ones(len(cols)),integrality=np.ones(len(cols)),
                     bounds=Bounds(0,ub[cols]),
                     constraints=LinearConstraint(M[:,cols],lo,rhs),
                     options={"time_limit":45.0,"mip_rel_gap":1.0})
            status=res.message
            if res.x is None:
                print(lens,"cutoff",cap,"odd rows",n,"private absorbers",len(private),
                      "remaining equalities",len(eq),"no witness:",status,flush=True)
                continue
            x[cols]=np.rint(res.x).astype(np.int64)
        residual=rhs-M@x
        if np.any(residual<0) or any(residual[i] for i in eq):
            print(lens,"cutoff",cap,"no verified lift",status,flush=True)
            continue
        for i,j in private.items(): x[j]=residual[i]
        assert np.all(M@x==rhs) and np.all((0<=x)&(x<=ub))
        assignment={f:int(x[j]) for j,f in enumerate(cells) if x[j]}
        assignment.update({f:1 for f in pins})
        assert all(sum(w*assignment.get(f,0) for f,w in a.items())==size(d)
                   for d,a in zip(odd,rr))
        touched={f for a in rr for f in a}
        small=sum(size(f)<=cap for f in touched)
        digest=sha256(repr(sorted(assignment.items())).encode()).hexdigest()[:20]
        print(lens,"cutoff",cap,"odd equations",n,"incident even cells",len(touched),
              "incident even cells at or below cutoff",small,"private absorbers",len(private),
              "remaining positive equalities",len(eq),"remaining MILP columns",len(cols),
              "exact bounded integer residual 0; nonzero orbits",len(assignment),
              "largest chosen count",max(assignment.values()),"digest",digest,flush=True)

for lens in [(5,), (4,2)]:
    branch(lens)
```
