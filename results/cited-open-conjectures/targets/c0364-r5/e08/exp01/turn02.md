```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from ctypes.util import find_library
from shutil import which
from time import monotonic
import numpy as np

start = monotonic()
print("Native exact arithmetic backends:",
      {s:find_library(s) for s in ("normaliz","ppl","isl","z3","cddgmp","4ti2","flint")},
      "compiler:", which("g++"), flush=True)

def lr(a,b,v,cap=4):
    if sum(a)+sum(b)!=sum(v) or any(x>y for x,y in zip(a,v)):
        return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={p:k for k,p in enumerate(cells)}
    top=[idx.get((i-1,j),-1) for i,j in cells]
    right=[idx.get((i,j+1),-1) for i,j in cells]
    last=len(b)-1
    while last>=0 and b[last]==0:
        last-=1
    hi0=[min(i,last) for i,j in cells]
    used=[0]*len(b)
    word=[0]*len(cells)
    def visit(k,lim):
        if k==len(cells):
            return 1
        lo=word[top[k]]+1 if top[k]>=0 else 0
        hi=min(hi0[k],word[right[k]]) if right[k]>=0 else hi0[k]
        ans=0
        for x in range(lo,hi+1):
            if used[x]==b[x] or (x and used[x]==used[x-1]):
                continue
            used[x]+=1
            word[k]=x
            ans+=visit(k+1,lim-ans)
            used[x]-=1
            if ans==lim:
                break
        return ans
    return visit(0,cap)

def rev(m,n):
    return int(f"{m:0{n}b}"[::-1],2)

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
                        if i!=j:
                            rows.append((j,i,rev(k,8),r))
    assert len(set(rows))==len(rows)==8499
    return np.array(sorted(rows),dtype=np.int16).T

H=horns()
bits=np.array([i.bit_count() for i in range(256)],dtype=np.int16)
# One column of height j adds 8*|I intersect [j]| - r*j to 8*Horn slack.
C=np.array([8*bits[H[f]&((1<<j)-1)]-H[3]*j
            for f in range(3) for j in range(1,8)],dtype=np.int8)
height=tuple(1+k%7 for k in range(21))
def loss(m):
    l=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(l,l[1:]))
L=list(map(loss,range(128)))
R=[rev(m,7) for m in range(128)]
reps=[]
for t in combinations_with_replacement(range(128),3):
    if sum(L[m] for m in t)==12 and 12<=sum(m.bit_count() for m in t)<=17:
        if t<=tuple(sorted(R[m] for m in t)):
            reps.append(t)
assert len(reps)==7885

def partitions(support,e):
    ds=[[0]*7 for _ in range(3)]
    for k in support+e:
        ds[k//7][k%7]+=1
    p=tuple(tuple(sum(d[j:]) for j in range(8)) for d in ds)
    dual=tuple(tuple(u[0]-x for x in u[::-1]) for u in p)
    choices=[]
    for z in (p,dual):
        q,rem=divmod(sum(map(sum,z)),8)
        assert not rem
        for j in range(3):
            i,k=[n for n in range(3) if n!=j]
            choices.append((sum(z[j]),z[i],z[j],tuple(q-y for y in z[k][::-1])))
    _,a,b,v=min(choices)
    return a,b,v

supp=[tuple(7*f+j for f,m in enumerate(t) for j in range(7) if m>>j&1) for t in reps]
weight=[sum(height[k] for k in u) for u in supp]
# Each layer is exhaustive in total excess (sum of positive gaps minus support size).
# A residual submultiset d is closed iff its trace is integral and all Horn slacks >=0.
# Decomposability is equivalent to some nonempty closed d with strict e-d.
zero=np.zeros(8499,dtype=np.int8)
dev={():zero}
closed=set()
strict=[set() for _ in reps]
allgens=[[] for _ in reps]
for layer in range(4):
    opts=list(combinations_with_replacement(range(21),layer))
    if layer:
        for e in opts:
            dev[e]=dev[e[:-1]]+C[e[-1]]
            if sum(height[k] for k in e)%8==0 and dev[e].min()>=0:
                closed.add(e)
    sub={}
    for e in opts:
        q=set()
        for m in range(1,1<<layer):
            if tuple(k for j,k in enumerate(e) if m>>j&1) in closed:
                q.add(tuple(k for j,k in enumerate(e) if not(m>>j&1)))
        sub[e]=tuple(sorted(q))
    by_trace=defaultdict(list)
    for e in opts:
        by_trace[-sum(height[k] for k in e)%8].append((sum(1<<k for k in set(e)),e))
    stats=Counter()
    bad=[]
    digest=sha256()
    for ti,(t,u,w) in enumerate(zip(reps,supp,weight)):
        if monotonic()-start>235:
            break
        base=C[list(u)].sum(axis=0,dtype=np.int16)
        mask=sum(1<<k for k in u)
        for want,e in by_trace[w%8]:
            if want & ~mask:
                continue
            stats["trace"]+=1
            if any(f in strict[ti] for f in sub[e]):
                strict[ti].add(e)
                stats["inherited"]+=1
                continue
            if (base+dev[e]).min()<8:
                continue
            strict[ti].add(e)
            a,b,v=partitions(u,e)
            count=lr(a,b,v)
            stats["gen_"+str(count)]+=1
            allgens[ti].append(e)
            digest.update(("%d,%d,%d:"%t + ",".join(map(str,e)) + "="+str(count)+"\n").encode())
            if count<4:
                bad.append((t,e,a,b,v,count))
        stats["reps_done"]+=1
    print("excess",layer,dict(stats),"cumulative strict patterns",sum(map(bool,strict)),
          "generator/count digest",digest.hexdigest(),"low",bad[:20],
          "seconds",round(monotonic()-start,1),flush=True)
    if stats["reps_done"]!=len(reps) or bad:
        break
```
