```python
from math import comb, factorial
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import random, time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow
from pysat.solvers import Solver

# Unrestricted distinguished support. In the v=2 branch block ranks 2,3
# are absent. Strengthen distinguished-first shifts by testing VC on the
# surviving block layers BEFORE replacing them by their downward shifts.
start=time.monotonic()
v=2
Q=1023^(3<<v)
R=range(128)
W=[comb(9,r) for r in range(10)]
pc=[a.bit_count() for a in R]
B=[1<<a for a in R]
lev=[sum(B[a] for a in R if pc[a]==s) for s in range(8)]
lo=[sum(B[a] for a in R if not a>>i&1) for i in range(7)]
j7=np.array([7-k for k in pc],dtype=np.int16)
pen=np.array([3*comb(9,j) for j in j7],dtype=np.int64)
rng=random.Random(7091705)
orders=[tuple(range(7)),tuple(reversed(range(7)))]
for _ in range(14):
    p=list(range(7));rng.shuffle(p);orders.append(tuple(p))
N=len(orders)

@lru_cache(None)
def universal(m):
    n=1<<m
    anti=[[-(a+1),-(b+1)] for a in range(n) for b in range(a+1,n) if a&b==a]
    ans=[]
    for s in range(n):
        clauses=list(anti);ids=list(range(1,n+1));g=n
        for i in range(m):
            nxt=[]
            for x,y in zip(ids[::2],ids[1::2]):
                g+=1;nxt.append(g)
                clauses.extend(([-g,x],[-g,y]) if s>>i&1 else ([-g,x,y],))
            ids=nxt
        with Solver(name='g3',bootstrap_with=clauses+[[ids[0]]]) as sol:
            if sol.solve():ans.append(s)
    return ans

lookup=np.zeros((128,N,128),dtype=np.int16)
for f in R:
    for o,p in enumerate(orders):
        free=[i for i in p if f>>i&1]
        for s in universal(len(free)):
            a=sum(1<<i for k,i in enumerate(free) if s>>k&1)
            lookup[f,o,a]=1

# M[e,j] is the maximum total size of a union of nine-point layers
# supported in e and NOT shattering a j-set. A missing trace v bans
# all ranks in [v,9-j+v]. This includes j=0, where only emptiness works.
weight=np.array([sum(W[r] for r in range(10) if e>>r&1)
                 for e in range(1024)],dtype=np.int64)
M=np.zeros((1024,10),dtype=np.int64)
for j in range(10):
    M[:,j]=np.maximum.reduce([weight[np.arange(1024)&~(((1<<(10-j))-1)<<t)]
                              for t in range(j+1)])
assert not M[:,0].any()

bans=sorted({Q&(7<<x) for x in range(8)})
bans=[m for m in bans if not any(n!=m and n&m==n for n in bans)]
choices=[(side,m) for side in range(2) for m in bans]
freepin=(-1,0)
@lru_cache(None)
def skeleton(sizes):
    aa=list(product(*(range(k+1) for k in sizes)))
    ar=[(a,r) for a in aa for r in range(10) if Q>>r&1]
    n=len(ar)
    wt=np.array([W[r]*int(np.prod([comb(k,t) for k,t in zip(sizes,a)]))
                 for a,r in ar],dtype=np.int64)
    e=[(i,n+j) for i,(a,r) in enumerate(ar) for j,(b,s) in enumerate(ar)
       if i!=j and r<=s and all(x<=y for x,y in zip(a,b))]
    links=np.array(e+[(2*n,i) for i in range(n)]+[(n+i,2*n+1) for i in range(n)],
                   dtype=np.int32).T
    return ar,wt,links,len(e)
def width(pins):
    groups=sorted((n,side,ban) for (side,ban),n in Counter(pins).items())
    ar,w,links,ne=skeleton(tuple(n for n,_,_ in groups))
    cap=w*np.array([all(not (ban>>r&1) or (a[k]==n if side==0 else a[k]==0)
                        for k,(n,side,ban) in enumerate(groups)) for a,r in ar])
    n=len(ar)
    mat=coo_matrix((np.concatenate((np.full(ne,65537,dtype=np.int64),cap,cap)),
                    links),shape=(2*n+2,2*n+2)).tocsr()
    return int(cap.sum())-int(maximum_flow(mat,2*n,2*n+1).flow_value)

def shift(row,i):
    l=row&lo[i];u=(row>>(1<<i))&lo[i]
    return (l|u)|((l&u)<<(1<<i))
ballot=[comb(9,s)-(comb(9,s-1) if s else 0) for s in range(5)]
dual=np.array([(a,b) for a in range(0,101,5) for b in range(0,101-a,5)],
              dtype=np.int64).T
aa,bb=dual
@lru_cache(12000)
def after(row,s):
    low=0;c=np.zeros(128,dtype=np.int64)
    for p in orders:
        h=row
        for i in p:h=shift(h,i)
        low+=(h&sum(lev[:7-s])).bit_count()
        f=h&lev[7-s]
        while f:
            b=f&-f;c[b.bit_length()-1]+=1;f-=b
    return low,c
def joint(pins,w):
    env=np.zeros((N,128),dtype=np.int16)
    bases=[0]*5
    for r in range(10):
        if not Q>>r&1:continue
        f=127;allowed=(1<<128)-1
        for i,(side,ban) in enumerate(pins):
            if ban>>r&1:
                f^=1<<i
                allowed &= (~lo[i] if side==0 else lo[i])
        env+=lookup[f]*(1<<r)
        for s in range(min(r,9-r)+1):bases[s]|=allowed
    # After shifting distinguished coordinates, each I-fiber is a union
    # of entire block layers and all its distinguished subfibers contain
    # it. Shattering a j-set in this fiber shatters (I,j) in the original.
    m0=M[env,j7]
    L1=int(m0.sum()); C1=(M[env,j7+1]-m0).sum(axis=0)
    L2=0;C2=np.zeros(128,dtype=np.int64)
    for s,b in enumerate(ballot):
        low,coeff=after(bases[s],s);L2+=b*low;C2+=b*coeff
    gm=[sum(1<<i for i,x in enumerate(pins) if x==p) for p in sorted(set(pins))]
    groups={}
    for a in R:groups.setdefault(tuple((a&m).bit_count() for m in gm),[]).append(a)
    ix=list(groups.values())
    A=np.array([C1[z].sum() for z in ix]);C=np.array([C2[z].sum() for z in ix])
    K=np.array([pen[z].sum() for z in ix])
    nums=((100-aa-bb)*N*w+aa*L1+bb*L2-800800*N
          +np.maximum(0,aa[:,None]*A+bb[:,None]*C-10*N*K).sum(axis=1))
    return int(nums.min())//(10*N)

# Prefix exclusions include every completion and every labeled relabeling.
# Accumulate descendants explicitly for unambiguous exact coverage counts.
jobs=list(combinations_with_replacement(range(len(choices)),7))
rng.shuffle(jobs)
prefix_cache={}
stats=Counter();lab=Counter();opens=[];tight=None
print("v",v,"minimal bans",[[r for r in range(10) if m>>r&1] for m in bans],
      "classes",len(jobs),flush=True)
for t,ids in enumerate(jobs):
    if time.monotonic()-start>263:break
    for depth in (4,6,7):
        tag=ids[:depth]
        if tag not in prefix_cache:
            pins=tuple(choices[i] for i in tag)+(freepin,)*(7-depth)
            w=width(pins)
            ub=None if w<=8008 else joint(pins,w)
            prefix_cache[tag]=(w,ub)
        w,ub=prefix_cache[tag]
        if w<=8008:
            status='width';break
        if ub<5:
            status='joint'
            if tight is None or ub>tight[0]:tight=(ub,w,tag)
            break
    else:
        status='open';opens.append((ub,w,ids))
    stats[status,depth]+=1
    mult=factorial(7)
    for n in Counter(ids).values():mult//=factorial(n)
    lab[status]+=mult
print("completed",sum(stats.values()),"not run",len(jobs)-sum(stats.values()),
      "outcomes",dict(stats),"labeled",dict(lab),"distinct bounds",len(prefix_cache),
      "largest successful integer joint bound",tight,flush=True)
if opens:
    print("open upper Delta and width ranges",min(z[0] for z in opens),
          max(z[0] for z in opens),min(z[1] for z in opens),max(z[1] for z in opens))
    print("top open branches",sorted(opens,reverse=True)[:12])
```
