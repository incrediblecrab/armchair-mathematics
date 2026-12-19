```python
from math import comb
from itertools import combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
import random, time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow
from pysat.solvers import Solver

# No restriction on the number or location of holes. Pin a missing trace
# on eight block points, and one on seven block points plus each singleton.
# Start with v=3 (v=5 is its complement), which has width at most 8990.
v = 3
ALL = 1023
Q = ALL ^ (3 << v)
W = [comb(9,r) for r in range(10)]
B = [1 << a for a in range(128)]
pop = [a.bit_count() for a in range(128)]
j7 = np.array([7-k for k in pop])
cost = np.array([3*comb(9,7-k) for k in pop], dtype=np.int64)
low7 = [sum(B[a] for a in range(128) if not a>>i&1) for i in range(7)]
levels = [sum(B[a] for a in range(128) if pop[a]==k) for k in range(8)]
rng = random.Random(9071704)
orders = [tuple(range(7)),tuple(reversed(range(7)))]
for _ in range(14):
    p=list(range(7)); rng.shuffle(p); orders.append(tuple(p))
N=len(orders)

# For antichains on m free distinguished coordinates compute the exact
# envelope AFTER all coordinate downshifts. For a single target S, its
# membership is an alternating OR/AND tree on the original indicator bits.
@lru_cache(None)
def universal(m):
    n=1<<m
    anti=[[-(a+1),-(b+1)] for a in range(n) for b in range(a+1,n) if a&b==a]
    good=[]
    for s in range(n):
        clauses=list(anti); ids=list(range(1,n+1)); gate=n
        for i in range(m):
            nxt=[]
            for x,y in zip(ids[::2],ids[1::2]):
                gate+=1; nxt.append(gate)
                if s>>i&1: clauses.extend(([-gate,x],[-gate,y]))
                else: clauses.append([-gate,x,y])
            ids=nxt
        with Solver(name='g3',bootstrap_with=clauses+[[ids[0]]]) as solver:
            if solver.solve(): good.append(s)
    return tuple(good)

# lookup[o,free,I]: possible membership after the distinguished downshifts
# for an antichain contained in a face with this set of free coordinates.
lookup=np.zeros((N,128,128),dtype=np.int16)
for o,p in enumerate(orders):
    for free in range(128):
        f=[i for i in p if free>>i&1]
        for s in universal(len(f)):
            a=sum(1<<i for k,i in enumerate(f) if s>>k&1)
            lookup[o,free,a]=1

def sh(row,i,lo):
    l=row&lo; u=(row>>(1<<i))&lo
    return (l|u)|((l&u)<<(1<<i))
blow=[sum(1<<a for a in range(512) if not a>>i&1) for i in range(9)]
blev=[sum(1<<a for a in range(512) if a.bit_count()==k) for k in range(10)]
hist=np.zeros((1024,10),dtype=np.int64)
for q in range(1024):
    row=sum(blev[r] for r in range(10) if q>>r&1)
    for i in range(9): row=sh(row,i,blow[i])
    hist[q]=[(row&l).bit_count() for l in blev]
assert all(sum(hist[1<<r,:])==W[r] for r in range(10))
prefix=np.column_stack((np.zeros(1024,dtype=np.int64),np.cumsum(hist,axis=1)))
ballot=[comb(9,s)-(comb(9,s-1) if s else 0) for s in range(5)]

# Exact width: average any feasible antichain indicator over the permutations
# preserving the seven singleton pins. Along every chain of the quotient the
# average sums to <=1 (lift the chain and apply one random relabeling).
# Weighted Dilworth on the quotient bounds even asymmetric selections.
@lru_cache(None)
def skeleton(sizes):
    aa=list(product(*(range(k+1) for k in sizes)))
    ar=[(a,r) for a in aa for r in range(10) if Q>>r&1]
    n=len(ar); source=2*n; sink=source+1
    w=np.array([W[r]*np.prod([comb(k,t) for k,t in zip(sizes,a)],dtype=np.int64)
                for a,r in ar],dtype=np.int64)
    e=[(i,n+j) for i,(a,r) in enumerate(ar) for j,(b,s) in enumerate(ar)
       if i!=j and r<=s and all(x<=y for x,y in zip(a,b))]
    links=np.array(e+[(source,i) for i in range(n)]+[(n+i,sink) for i in range(n)],
                   dtype=np.int32).T
    return ar,w,links,len(e)
def width(counts):
    # Sort groups by their multiplicities for skeleton reuse.
    groups=sorted((n,side,ban) for (side,ban),n in counts.items())
    ar,w,links,ne=skeleton(tuple(n for n,_,_ in groups))
    cap=w*np.array([all(not (ban>>r&1) or
                         (a[k]==n if side==0 else a[k]==0)
                         for k,(n,side,ban) in enumerate(groups)) for a,r in ar])
    n=len(ar)
    mat=coo_matrix((np.concatenate((np.full(ne,65537,dtype=np.int64),cap,cap)),
                    links),shape=(2*n+2,2*n+2)).tocsr()
    return int(cap.sum())-int(maximum_flow(mat,2*n,2*n+1).flow_value)

# Combine the width with multiple joint shift-order inequalities. a,b are
# nonnegative dual multipliers in tenths; a+b<=100 so the leftover size
# coefficient multiplies the width. Every evaluation is an integer upper
# certificate for 10*N*Delta (not a floating optimization).
def joint(pins,w):
    free=[]; rowm=[0]*128
    for r in range(10):
        f=127; must=avoid=0
        for i,(side,ban) in enumerate(pins):
            if ban>>r&1:
                f ^= 1<<i
                if side==0: must|=1<<i
                else: avoid|=1<<i
        free.append(f)
        if Q>>r&1:
            for a in range(128):
                if a&must==must and not a&avoid:rowm[a]|=1<<r
    env=np.zeros((N,128),dtype=np.int16)
    for r in range(10):
        if Q>>r&1: env+=lookup[:,free[r],:]*(1<<r)
    L1=int(prefix[env,j7].sum())
    C1=hist[env,j7].sum(axis=0)
    L2=0; C2=np.zeros(128,dtype=np.int64)
    for s,b in enumerate(ballot):
        allow=((1<<(10-2*s))-1)<<s
        base=sum(B[a] for a,m in enumerate(rowm) if m&allow)
        low=sum(levels[:7-s])
        for p in orders:
            row=base
            for i in p:row=sh(row,i,low7[i])
            L2+=b*(row&low).bit_count()
            u=row&levels[7-s]
            while u:
                t=u&-u; C2[t.bit_length()-1]+=b; u-=t
    # Symmetrize coefficients within identical pin groups. This does NOT
    # require the selected section to have the extra host symmetries.
    cls={}
    group_masks=[sum(1<<i for i,x in enumerate(pins) if x==p)
                 for p in sorted(set(pins))]
    for a in range(128):
        cls.setdefault(tuple((a&m).bit_count() for m in group_masks),[]).append(a)
    ix=list(cls.values())
    A=np.array([sum(C1[z]) for z in ix],dtype=np.int64)
    C=np.array([sum(C2[z]) for z in ix],dtype=np.int64)
    K=np.array([sum(cost[z]) for z in ix],dtype=np.int64)
    dual=[(a,b) for a in range(0,101,5) for b in range(0,101-a,5)]
    a,b=np.array(dual,dtype=np.int64).T
    num=((100-a-b)*N*w+a*L1+b*L2-800800*N
         +np.maximum(0,a[:,None]*A+b[:,None]*C-10*N*K).sum(axis=1))
    u=int(num.min())//(10*N)
    return u

# Dominance is safe: a missing cell banning more allowed ranks is contained
# in the host of a cell banning fewer. Include both values of the singleton.
bans=sorted({Q&(7<<x) for x in range(8)})
bans=[m for m in bans if not any(n!=m and n&m==n for n in bans)]
choices=[(side,m) for side in (0,1) for m in bans]
jobs=list(combinations_with_replacement(choices,7))
rng.shuffle(jobs)
print("v",v,"minimal bans",[[r for r in range(10) if m>>r&1] for m in bans],
      "host classes",len(jobs),"universal shift envelope sizes",
      [len(universal(m)) for m in range(8)],flush=True)
start=time.monotonic(); stats=Counter(); weights=Counter(); hardest=[]
from math import factorial
for pins in jobs:
    if time.monotonic()-start>258:break
    counts=Counter(pins)
    mult=factorial(7)
    for n in counts.values():mult//=factorial(n)
    w=width(counts)
    if w<=8008:
        how='width'
    else:
        ub=joint(pins,w)
        how='joint' if ub<5 else 'open'
        if how=='open':
            hardest.append((ub,w,pins))
    stats[how]+=1;weights[how]+=mult
print("classes",dict(stats),"labeled pin assignments",dict(weights),
      "not run",len(jobs)-sum(stats.values()),flush=True)
if hardest:
    print("open delta bound range",min(x[0] for x in hardest),max(x[0] for x in hardest),
          "width range",min(x[1] for x in hardest),max(x[1] for x in hardest))
    print("loosest five (upper Delta,width,pins)",sorted(hardest,reverse=True)[:5])
```
