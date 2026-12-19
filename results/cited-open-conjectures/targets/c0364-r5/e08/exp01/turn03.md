```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from functools import reduce
from math import gcd
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from shutil import which
from ctypes.util import find_library
import numpy as np
from scipy.optimize import linprog

# Keep a private, replayable copy of the exact cone setup if runs share storage.
work = Path(mkdtemp(prefix="ktt_s9_"))
source = r'''
from itertools import combinations, combinations_with_replacement
from collections import defaultdict
from functools import lru_cache
import numpy as np

def lr(a,b,v,cap=4):
    if sum(a)+sum(b)!=sum(v) or any(x>y for x,y in zip(a,v)):
        return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={p:k for k,p in enumerate(cells)}
    top=[idx.get((i-1,j),-1) for i,j in cells]
    right=[idx.get((i,j+1),-1) for i,j in cells]
    last=max((i for i,x in enumerate(b) if x),default=-1)
    hi0=[min(i,last) for i,j in cells]
    used=[0]*len(b)
    word=[0]*len(cells)
    def visit(k,lim):
        if k==len(cells): return 1
        lo=word[top[k]]+1 if top[k]>=0 else 0
        hi=min(hi0[k],word[right[k]]) if right[k]>=0 else hi0[k]
        ans=0
        for x in range(lo,hi+1):
            if used[x]==b[x] or (x and used[x]==used[x-1]): continue
            used[x]+=1
            word[k]=x
            ans+=visit(k+1,lim-ans)
            used[x]-=1
            if ans==lim: break
        return ans
    return visit(0,cap)

def rev(m,n): return int(f"{m:0{n}b}"[::-1],2)
def horns():
    rows=[]
    for r in range(1,8):
        items=[]
        sizes=defaultdict(list)
        for I in combinations(range(8),r):
            p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
            m=sum(1<<i for i in I)
            items.append((m,p))
            sizes[sum(p)].append((m,p))
        for t,(i,a) in enumerate(items):
            for j,b in items[t:]:
                for k,v in sizes[sum(a)+sum(b)]:
                    if lr(a,b,v,2)==1:
                        rows.append((i,j,rev(k,8),r))
                        if i!=j: rows.append((j,i,rev(k,8),r))
    assert len(set(rows))==len(rows)==8499
    return np.array(sorted(rows),dtype=np.int16).T
H=horns()
bits=np.array([i.bit_count() for i in range(256)],dtype=np.int16)
C=np.array([8*bits[H[f]&((1<<j)-1)]-H[3]*j
            for f in range(3) for j in range(1,8)],dtype=np.int16)
def loss(m):
    l=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(l,l[1:]))
L=list(map(loss,range(128)))
R=[rev(m,7) for m in range(128)]
reps=[t for t in combinations_with_replacement(range(128),3)
      if sum(L[m] for m in t)==12 and 12<=sum(m.bit_count() for m in t)<=17
      and t<=tuple(sorted(R[m] for m in t))]
assert len(reps)==7885
def support(t):
    return tuple(7*f+j for f,m in enumerate(t) for j in range(7) if m>>j&1)
def parts(u,x):
    ds=[[0]*7 for _ in range(3)]
    for k,y in zip(u,x): ds[k//7][k%7]=int(y)
    p=tuple(tuple(sum(d[j:]) for j in range(8)) for d in ds)
    dual=tuple(tuple(v[0]-y for y in v[::-1]) for v in p)
    choices=[]
    for z in (p,dual):
        q,rem=divmod(sum(map(sum,z)),8)
        assert not rem
        for j in range(3):
            i,k=[n for n in range(3) if n!=j]
            choices.append((sum(z[j]),z[i],z[j],tuple(q-y for y in z[k][::-1])))
    return min(choices)[1:]

def dominated_reduce(t):
    # All deleted rows are implied by a retained row plus nonnegative
    # gap coordinates. Use raw rows so scaling is identical for this test.
    u=support(t)
    raw=np.unique(C[list(u)].T,axis=0)
    if np.any(np.all(raw==0,axis=1)): return None
    d=len(u)
    ids=np.arange(len(raw))
    smaller=[]
    for j in range(d):
        lut={}
        for v in np.unique(raw[:,j]):
            lut[int(v)]=int.from_bytes(np.packbits(raw[:,j]<=v,bitorder="little").tobytes(),"little")
        smaller.append(lut)
    allbits=(1<<len(raw))-1
    keep=[]
    for i,row in enumerate(raw.tolist()):
        if min(row)>=0: continue
        dom=allbits^(1<<i)
        for j,v in enumerate(row):
            dom &= smaller[j][v]
            if not dom: break
        if not dom: keep.append(i)
    D=np.vstack([np.eye(d,dtype=np.int16),raw[keep]])
    D=D//np.gcd.reduce(np.abs(D),axis=1)[:,None]
    return np.unique(D,axis=0)
'''
(work/"setup9.py").write_text(source)
exec(source)
print("Private setup:",str(work/"setup9.py"),sha256(source.encode()).hexdigest(),flush=True)
print("Other cone engines:",
      {s:which(s) for s in ("Singular","polymake","portabug","lrs","redund","latte-integrale","M2","sage","gap","scip")},
      {s:find_library(s) for s in ("singular-Singular","glpk","scip","gmpxx","linbox","polymake","eantic","4ti2common")},flush=True)

# Floating LP is only a way to propose certificates. A redundancy below
# is accepted only with an exact nonnegative integral Farkas identity.
from fractions import Fraction
from math import lcm
def reduces(t):
    u=support(t)
    D=dominated_reduce(t)
    if D is None: return print(t,"identically zero Horn row",flush=True)
    D=D.astype(np.int64)
    n,d=D.shape
    feasible=linprog(np.zeros(d),A_ub=-D,b_ub=-np.ones(n),bounds=(None,None),method="highs")
    if not feasible.success: return print(t,"strict feasibility not established",flush=True)
    # First test rows with high slack at a strict rationally roundable vector.
    anchor=np.rint(feasible.x*1000).astype(np.int64)
    assert np.min(D@anchor)>0
    active=np.ones(n,dtype=bool)
    cert=[]
    for i in np.argsort(-(D@anchor)):
        ids=np.flatnonzero(active & (np.arange(n)!=i))
        res=linprog(np.ones(len(ids)),A_eq=D[ids].T,b_eq=D[i],
                    bounds=(0,None),method="highs")
        if not res.success: continue
        p=np.flatnonzero(res.x>1e-8)
        coeff=[Fraction(float(res.x[j])).limit_denominator(10000) for j in p]
        den=lcm(*(x.denominator for x in coeff))
        num=[int(x*den) for x in coeff]
        if max([den]+num)>10**9: continue
        if not np.array_equal(np.array(num,dtype=np.int64)@D[ids[p]],den*D[i]): continue
        assert min(num)>0
        cert.append((int(i),den,list(zip(map(int,ids[p]),num))))
        active[i]=False
    facets=D[active]
    np.savez_compressed(work/("cone_%d_%d_%d.npz"%t),D=D,A=facets,anchor=anchor)
    import json
    (work/("farkas_%d_%d_%d.json"%t)).write_text(json.dumps(cert))
    print(t,"gaps",d,"rows after dominance",n,"after exact Farkas reduction",len(facets),
          "anchor excess",int(sum(anchor)-d),"facet hash",
          sha256(facets.astype("<i4").tobytes()).hexdigest()[:20],flush=True)

ts=[(8,127,127),(14,31,122),reps[0],reps[len(reps)//2],reps[-1]]
begin=monotonic()
for t in dict.fromkeys(ts):
    reduces(t)
    print("seconds",round(monotonic()-begin,1),flush=True)
```
