```python
from itertools import product, combinations
from collections import Counter
from math import perm
from pysat.solvers import Minisat22

# Classify the shared-ear octagon for ALL positive fan-length triples,
# including short junction-to-junction runs. Two fan profiles are equivalent
# if they preserve both end pairs and the maximal supply to their hub.
bit = [1 << i for i in range(4)]
cap = lambda s: 15 if s.bit_count() >= 3 else s
def maximal(T):
    D = {}
    for *ends,m in T:
        D.setdefault(tuple(ends),set()).add(m)
    return frozenset((*e,m) for e,ms in D.items() for m in ms
                     if not any(n != m and m&n == m for n in ms))
T = maximal((a,b,a,b,bit[a]|bit[b]) for a,b in product(range(4),repeat=2))
representatives = {}
L = 1
while T not in representatives:
    representatives[T] = L
    T = maximal((a,b,z,w,cap(m|bit[w])) for a,b,y,z,m in T
                for w in (1,2,3) if y != 0 and y != w)
    L += 1
    assert L <= 40
print("maximal fan profiles (length,size)", [(j,len(t)) for t,j in representatives.items()],
      "first repeat", L, "=", representatives[T], flush=True)

core = [set() for _ in range(8)]
def join(N,i,j):
    N[i].add(j)
    N[j].add(i)
for i in range(8): join(core,i,(i+1)%8)
for i in (0,2,4,6): join(core,i,(i+2)%8)
join(core,0,4)
def build(lens):
    r=sum(lens)
    N=[s.copy() for s in core]+[set() for _ in range(r)]
    for i in range(6): join(N,i,8)
    d=0
    for h,L in zip((6,7,0),lens):
        for j in range(L+1): join(N,h,8+(j+d)%r)
        for j in range(L): join(N,8+(j+d)%r,8+(j+d+1)%r)
        d+=L
    assert all(N[i]-core[i]=={8} for i in range(1,6))
    return N
X=lambda i,k: 1+4*i+k
def cnf(N):
    for i,s in enumerate(N):
        yield [X(i,k) for k in range(4)]
        for a,b in combinations(range(4),2): yield [-X(i,a),-X(i,b)]
        assert len(s)>=3
        for a,b in combinations(range(4),2):
            yield [X(w,k) for w in s for k in (a,b)]
def orbits(t=()):
    if len(t)==8:
        yield t
    else:
        for x in range(min(4,max(t,default=-1)+2)):
            yield from orbits(t+(x,))

# Necessary joint local test at ALL five single-supplier core vertices.
# Test the remaining exact rim constraints even with the supplier pinned.
cases=[]
for t in orbits():
    ns=[{t[w] for w in s} for s in core]
    qs=[q for q in range(4) if all(len(ns[i]|{q})>=3 for i in range(1,6))]
    cv=all(len(s)>=min(3,len(core[i])) for i,s in enumerate(ns))
    cases.append((t,perm(4,len(set(t))),qs,cv))
print("labeled core maps with jointly feasible supplier",
      sum(w for _,w,qs,_ in cases if qs),"/",4**8,
      "labeled locally feasible (core,supplier) pairs",sum(w*len(qs) for _,w,qs,_ in cases),
      flush=True)

# Compare the actual projection, not merely its cardinality. A row is
# a 4-bit mask of all extendible supplier colors for that core orbit.
classes={}
stats={}
worst=None
for lens in product(representatives.values(),repeat=3):
    N=build(lens)
    rows=bytearray()
    H=Counter()
    with Minisat22(bootstrap_with=list(cnf(N))) as sat:
        for t,wt,qs,cv in cases:
            mask=0
            pins=[X(i,k) for i,k in enumerate(t)]
            for q in qs:
                if sat.solve(assumptions=pins+[X(8,q)]):
                    pos=set(sat.get_model())
                    c=[next(k for k in range(4) if X(i,k) in pos) for i in range(len(N))]
                    assert tuple(c[:8])==t and c[8]==q
                    assert all(len({c[w] for w in s})>=min(3,len(s)) for s in N)
                    mask |= bit[q]
                elif worst is None:
                    worst=(lens,t,q)
            rows.append(mask)
            H["extending core maps"]+=wt*bool(mask)
            H["extending core-valid maps"]+=wt*(cv and bool(mask))
            H["extending pinned pairs"]+=wt*mask.bit_count()
            H["local passes but core map fails"]+=wt*(bool(qs) and not mask)
            H["local passes but pinned pair fails"]+=wt*(len(qs)-mask.bit_count())
    key=bytes(rows)
    classes.setdefault(key,[]).append(lens)
    stats[key]=dict(H)
print("length triples tested",sum(map(len,classes.values())),"distinct exact projections",len(classes))
for key,ls in sorted(classes.items(),key=lambda z:-len(z[1]))[:20]:
    print("triple count",len(ls),"representative",ls[0],stats[key])
print("first locally feasible but globally impossible pin",worst)
```
