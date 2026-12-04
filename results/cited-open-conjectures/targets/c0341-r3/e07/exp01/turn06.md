```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np

start = monotonic()
def E(n): return tuple(combinations(range(n),2))
def move(x,perm): return tuple(x[i] for i in perm)
def emap(n,v):
    return tuple(E(n).index(tuple(sorted((v[a],v[b])))) for a,b in E(len(v)))
per = {n:list(permutations(range(n))) for n in (4,5)}
pe = {n:[emap(n,v) for v in per[n]] for n in per}
@lru_cache(None)
def canon(n,p): return min((move(p,e),j) for j,e in enumerate(pe[n]))
def tri(a,b,c): return 2*max(a,b,c)<=a+b+c<=9
def valid(n,p):
    d=dict(zip(E(n),p))
    return all(tri(d[a,b],d[a,c],d[b,c]) for a,b,c in combinations(range(n),3))
P4=sorted({canon(4,p)[0] for p in product(range(1,5),repeat=6) if valid(4,p)})
id4={p:i for i,p in enumerate(P4)}
P5=set()
for p in P4:
    d=dict(zip(E(4),p))
    for s in product(range(1,5),repeat=4):
        q=tuple(s[a] if b==4 else d[a,b] for a,b in E(5))
        if valid(5,q): P5.add(canon(5,q)[0])
P5=sorted(P5)

T=[i for i in range(128) if i.bit_count()==3]
def key(r):
    return tuple(sorted(sum(((x>>j)&1)<<i for i,x in enumerate(r)) for j in range(7)))
def step(old):
    new={}
    for r in old:
        for t in T:
            s=r+(t,)
            new.setdefault(key(s),s)
    return list(new.values())
R=[()]
for _ in range(4): R=step(R)
R4,R5=R,step(R)
oi4={key(r):i for i,r in enumerate(R4)}
def dist(r): return [3-(r[a]&r[b]).bit_count() for a,b in E(len(r))]
D5=np.array([dist(r) for r in R5],dtype=np.int8)
def comp(D,p):return np.all((D<=p)&(D>=np.array(p)-1),axis=1)
relab=np.array([[oi4[key(move(r,v))] for r in R4] for v in per[4]])
aut=[[j for j,e in enumerate(pe[4]) if move(p,e)==p] for p in P4]
F=list(combinations(range(5),4))
fe=[emap(5,v) for v in F]
fo=np.array([[oi4[key(move(r,v))] for r in R5] for v in F])
def iterate(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def bset(xs): return sum(1<<int(i) for i in set(xs))
def minimal(xs):
    ans=[]
    for x in sorted(set(xs),key=int.bit_count):
        if not any((y&x)==y for y in ans): ans.append(x)
    return ans
@lru_cache(None)
def transform(m,j): return bset(relab[j,i] for i in iterate(m))

class Bag:
    def __init__(self,p):
        idx=np.flatnonzero(comp(D5,p))
        self.n=len(idx)
        self.full=(1<<self.n)-1
        self.labels=[]
        self.cols=[]
        self.mem=[{} for _ in F]
        for j,e in enumerate(fe):
            q,perm=canon(4,move(p,e))
            self.labels.append(id4[q])
            col={}
            for t,i in enumerate(relab[perm,fo[j,idx]].tolist()):
                col[i]=col.get(i,0)|(1<<t)
            self.cols.append(col)
    def project(self,j,rows):
        return sum(1<<i for i,v in self.cols[j].items() if v&rows)
    def lift(self,j,m):
        c=self.mem[j]
        if m not in c:c[m]=sum(v for i,v in self.cols[j].items() if m>>i&1)
        return c[m]

bags=[Bag(p) for p in P5]
def messages(one=None):
    raw=[set() for _ in P4]
    for b in bags:
        for j,L in enumerate(b.labels):
            if one is None: raw[L].add(b.project(j,b.full));continue
            for k,K in enumerate(b.labels):
                # Include k=j: two adjacent leaves on the same separator.
                for m in one[K]:
                    raw[L].add(b.project(j,b.lift(k,m)))
    out=[]
    for L,S in enumerate(raw):
        a=minimal(S)
        out.append(minimal(transform(m,j) for m in a for j in aut[L]))
    return out
one=messages()
two=messages(one)
for name,tab in [('one',one),('two',two)]:
    print(name,"minimal branch messages total, range per label, smallest domain:",
          sum(map(len,tab)),(min(map(len,tab)),max(map(len,tab))),
          min(m.bit_count() for ss in tab for m in ss),flush=True)

# Every 4-tree on 9 vertices has a clique tree of five K5 bags. Its centroid
# has only one- or two-bag branches. A failed coloring requires choosing
# branches of total cost <=4 whose lifted allowed-row sets are disjoint in
# aggregate. Solve that small set-cover decision exactly, allowing face reuse.
# If an overly restrictive filled 4-tree fails, it is NOT a planar witness.
def center(b,deadline):
    if not b.full:return "bad",()
    opts=[]
    for cost,tab in [(1,one),(2,two)]:
        by_mask={}
        for j,L in enumerate(b.labels):
            for m in tab[L]:
                v=b.lift(j,m)
                by_mask[v]=(cost,j,m)
        for v in minimal(by_mask):
            if not any(c<=cost and (w&v)==w for w,(c,_,_) in opts):
                opts.append((v,by_mask[v]))
    robust=b.full
    for v,_ in opts:robust &= v
    if robust:return "robust",None
    # Pick a surviving witness row killed by the fewest available branches.
    kill=[[] for _ in range(b.n)]
    for v,desc in opts:
        for i in iterate(b.full^v):kill[i].append((v,desc))
    order=sorted(range(b.n),key=lambda i:len(kill[i]))
    @lru_cache(None)
    def rec(s,k):
        if not s:return ()
        if not k:return None
        if monotonic()>deadline:raise TimeoutError
        pivot=next(i for i in order if s>>i&1)
        smaller={}
        for v,desc in kill[pivot]:
            c=desc[0]
            if c<=k:
                x=s&v
                if x not in smaller or c<smaller[x][0]:
                    smaller[x]=desc
        for x,desc in sorted(smaller.items(),key=lambda z:(z[0].bit_count(),z[1][0])):
            if desc[0]==k and x:continue
            tail=rec(x,k-desc[0])
            if tail is not None:return (desc,)+tail
        return None
    sol=rec(b.full,4)
    return ("excluded",None) if sol is None else ("bad",sol)
counts=Counter()
for i,b in enumerate(bags):
    if monotonic()-start>228:break
    try:
        ans,proof=center(b,min(start+231,monotonic()+1.0))
    except TimeoutError:
        ans,proof="timeout",None
    counts[ans]+=1
    if ans=="bad" and counts[ans]<=3:
        print("uncolorable filled-tree center",P5[i],"branch costs/faces",
              [(c,j) for c,j,m in proof],flush=True)
    if (i+1)%150==0:print("centers",i+1,dict(counts),flush=True)
print("center classification",dict(counts),"out of",len(bags),
      "elapsed",round(monotonic()-start,2),flush=True)
```
