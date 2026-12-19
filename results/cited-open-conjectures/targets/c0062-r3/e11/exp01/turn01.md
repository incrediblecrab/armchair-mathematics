```python
import os, tempfile, pickle, time
from pathlib import Path
from collections import Counter, defaultdict
from functools import cache
from itertools import product, accumulate
import numpy as np

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="mac14-", dir=".")).resolve()
print("work", str(work), flush=True)

@cache
def parts(n, cap=14):
    if not n:
        return ((),)
    return tuple((a,) + b for a in range(min(n, cap), 0, -1)
                 for b in parts(n-a, a))

P = [parts(n) for n in range(15)]
idx = [{p:i for i,p in enumerate(ps)} for ps in P]
def Q(p): return sum(a*(a-1)//2 for a in p)
def N(p): return sum(i*a for i,a in enumerate(p))
@cache
def pref(p): return tuple(accumulate(p + (0,)*(14-len(p))))
def dom(p,v): return all(x >= y for x,y in zip(pref(p),pref(v)))
def strict(p,v):
    return (len(p)>1 and len(p)<len(v) and
            all(x>y for x,y in zip(pref(p)[:len(v)-1],pref(v)[:len(v)-1])))

for n in (13,14):
    pairs = [(p,v) for p in P[n] for v in P[n] if dom(p,v)]
    cnt = sum(strict(p,v) for p,v in pairs)
    print("n, rows, reductions, strict:", n,len(P[n]),len(pairs)-len(P[n])-cnt,cnt)

@cache
def boxes(p):
    return {(i,j):(w-j-1, sum(v>j for v in p[i+1:]))
            for i,w in enumerate(p) for j in range(w)}
@cache
def C(p):
    return Counter((a,l+1) for a,l in boxes(p).values())

def strip_factors(p,v):
    # c_p/c_v times psi_{p/v}; psi is b_v/b_p on R minus C.
    z = C(p).copy()
    z.subtract(C(v))
    extra = boxes(p).keys() - boxes(v).keys()
    rows, cols = {i for i,j in extra}, {j for i,j in extra}
    for (i,j),(a,l) in boxes(v).items():
        if i in rows and j not in cols:
            A,L = boxes(p)[i,j]
            z[a,l+1] += 1
            z[a+1,l] -= 1
            z[A,L+1] -= 1
            z[A+1,L] += 1
    return +z, -z

def slide(x,a,b,sign):
    u,v=x.shape[-2:]
    if a<u and b<v:
        dest=x[...,a:,b:]
        src=x[...,:u-a,:v-b]
        if sign==1: dest += src
        else: dest -= src

def shift_limit(a,b,u,v):
    return min((u-1)//a if a else 10**6, (v-1)//b if b else 10**6)

J = {():np.ones((1,1,1),dtype=np.int64)}
peak = {():1}
LIMIT=(1<<62)-1
for n in range(1,15):
    for p in P[n]:
        u,v = Q(p)+1, n+N(p)+1
        out=np.zeros((len(P[n]),u,v),dtype=np.int64)
        groups=defaultdict(list)
        bound=0
        for ip,mu in enumerate(P[n]):
            if dom(p,mu):
                groups[mu[0]].append((ip,idx[n-mu[0]][mu[1:]]))
        for short in product(*(range(lo,hi+1) for hi,lo in zip(p,p[1:]+(0,)))):
            nu=tuple(x for x in short if x)
            h=n-sum(nu)
            if h not in groups: continue
            pairs=[(i,j) for i,j in groups[h] if dom(nu,P[n-h][j])]
            if not pairs: continue
            ii,jj=map(list,zip(*pairs))
            pos,neg=strip_factors(p,nu)
            B=peak[nu] << sum(pos.values())
            for (a,b),m in neg.items():
                B *= (1 << shift_limit(a,b,u,v).bit_length())**m
            x=np.zeros((len(ii),u,v),dtype=object if B>LIMIT else np.int64)
            prev=J[nu]
            w=min(v,prev.shape[2])
            x[:,:prev.shape[1],:w]=prev[jj,:,:w]
            for (a,b),m in pos.items():
                for _ in range(m): slide(x,a,b,-1)
            for (a,b),m in neg.items():
                for _ in range(m):
                    s=1
                    while s<=shift_limit(a,b,u,v):
                        slide(x,s*a,s*b,1)
                        s*=2
            actual=max(int(x.max()),-int(x.min()))
            if out.dtype!=object and bound+actual>LIMIT:
                out=out.astype(object)
            out[ii] += x.astype(out.dtype,copy=False)
            bound+=actual
        peak[p]=max(int(out.max()),-int(out.min()))
        J[p]=out.astype(np.int64) if out.dtype==object and peak[p]<=LIMIT else out
    if n>=12: print("branched",n,"seconds",round(time.monotonic()-start,2),flush=True)

assert J[(2,)][idx[2][(1,1)]].tolist()==[[1,-2,1],[1,-2,1]]
H={}
for p in P[14]:
    x=J[p][:,0,:].copy()
    for (a,b),m in C(p).items():
        if a: continue
        for _ in range(m):
            s=b
            while s<x.shape[1]:
                x[:,s:]+=x[:,:-s]
                s*=2
    assert x[idx[14][p],0]==1 and not np.any(x[idx[14][p],1:])
    y=x.copy()
    for (a,b),m in C(p).items():
        if not a:
            for _ in range(m): y[:,b:]-=y[:,:-b]
    assert np.array_equal(y,J[p][:,0,:])
    H[p]=x
with (work/"branch.pkl").open("xb") as f:
    pickle.dump((P[14], {p:J[p] for p in P[14]}, H),f,protocol=5)
print("saved bytes", (work/"branch.pkl").stat().st_size,
      "largest absolute integral monomial coefficient",max(peak.values()),
      "seconds",round(time.monotonic()-start,2))
```
