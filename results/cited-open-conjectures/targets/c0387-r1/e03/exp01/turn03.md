```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import chain, combinations, permutations, product
from math import comb, gcd
from random import Random
from time import monotonic
import networkx as nx
import numpy as np

rng = Random(260328)
start = monotonic()
W = 6
masks = tuple(m for m in range(1 << W) if m.bit_count() in (2, 3))

def rows(V):
    owner = [0]*W
    out = []
    for j,m in enumerate(V,1):
        lanes = [i for i in range(W) if m >> i & 1]
        out.append(tuple(sorted(owner[i] for i in lanes)))
        for i in lanes:
            owner[i] = j
    return tuple(out),owner

def canon(R):
    levels = defaultdict(list)
    depth = [0]
    for v,row in enumerate(R,1):
        depth.append(1+max(depth[i] for i in row))
        levels[depth[-1]].append(v)
    label = [0]*(len(R)+1)
    def rec(j,first):
        groups = defaultdict(list)
        for v in levels[j]:
            groups[tuple(sorted(label[p] for p in R[v-1]))].append(v)
        keys = sorted(groups)
        prefix = tuple(p for p in keys for _ in groups[p])
        if j==len(levels):
            return prefix
        best = None
        for blocks in product(*(permutations(groups[p]) for p in keys)):
            for idx,v in enumerate(chain.from_iterable(blocks),first):
                label[v] = idx
            rest = rec(j+1,first+len(prefix))
            if best is None or rest<best:
                best = rest
        return prefix+best
    return rec(1,1)

def identify(V):
    R,owner = rows(V)
    return min(canon(R),canon(rows(V[::-1])[0]))

def connected_nonplanar(V):
    R,owner = rows(V)
    G = nx.Graph()
    G.add_nodes_from(range(len(V)+2))
    G.add_edges_from((p,v) for v,row in enumerate(R,1) for p in row)
    G.add_edges_from((p,len(V)+1) for p in owner)
    return (nx.is_connected(G.subgraph(range(1,len(V)+1)))
            and not nx.check_planarity(G)[0])

def comps(k,w):
    if w==1:
        yield (k,)
    else:
        for i in range(k+1):
            for x in comps(k-i,w-1):
                yield (i,)+x

@lru_cache(None)
def states(k):
    return np.array(tuple(comps(k,W)),dtype=np.int32)

@lru_cache(None)
def group(k,m):
    x = states(k)
    key = np.zeros(len(x),dtype=np.int64)
    for i in range(W):
        if not (m>>i)&1:
            key = key*(k+1)+x[:,i]
    order = np.argsort(key,kind="stable").astype(np.int32)
    starts = np.r_[0,1+np.flatnonzero(np.diff(key[order]))].astype(np.int32)
    ids = np.empty_like(order)
    sizes = np.diff(np.r_[starts,len(x)])
    ids[order] = np.repeat(np.arange(len(starts),dtype=np.int32),sizes)
    return order,starts,ids,int(sizes.max())

limit = (1<<63)-1
@lru_cache(384)
def half(k,V):
    if not V:
        return np.ones(len(states(k)),dtype=np.int64),1
    a,maximum = half(k,V[:-1])
    order,starts,ids,size = group(k,V[-1])
    if maximum*size>limit and a.dtype!=object:
        a = a.astype(object)
    b = np.add.reduceat(a[order],starts)
    return b[ids],int(b.max())

def L(k,V):
    if k==0:
        return 1
    j = len(V)//2
    a,u = half(k,V[:j])
    b,v = half(k,V[j:][::-1])
    if len(a)*u*v>limit and a.dtype!=object and b.dtype!=object:
        a = a.astype(object)
    return int(a@b)

def evaluate(V,extra=False):
    s = sum(m.bit_count()-1 for m in V)
    ls = tuple(L(k,V) for k in range(s//2+1+int(extra)))
    h = tuple(sum((-1)**i*comb(W+s,i)*ls[j-i] for i in range(j+1))
              for j in range(len(ls)))
    g = []
    for j in range(s//2+1):
        g.append(h[j]-sum(comb(s-2*a,j-a)*v for a,v in enumerate(g)))
    if extra:
        assert h[-1]==h[s-len(h)+1],(V,ls,h,g)
    return ls,h,tuple(g)

@lru_cache(4000)
def root_counts(g):
    p = list(g)
    while p[-1]==0:
        p.pop()
    d = len(p)-1
    if not d:
        return 0,0
    q = [i*p[i] for i in range(1,d+1)]
    signs = [(1 if p[-1]>0 else -1,d)]
    while q:
        signs.append((1 if q[-1]>0 else -1,len(q)-1))
        r = p[:]
        lc,sgn = abs(q[-1]),signs[-1][0]
        while len(r)>=len(q):
            a,j = r[-1]*sgn,len(r)-len(q)
            r = [x*lc for x in r]
            for i,b in enumerate(q):
                r[j+i] -= a*b
            while r and not r[-1]:
                r.pop()
            if r:
                c = gcd(*r)
                if c>1:
                    r = [x//c for x in r]
        p,q = q,[-x for x in r]
    def var(seq):
        return sum(x!=y for x,y in zip(seq,seq[1:]))
    return (var([a*(-1)**i for a,i in signs])-var([a for a,i in signs]),
            d-signs[-1][1])

def metrics(h,g):
    d = len(g)-1
    ratio = min(Fraction(g[i],h[i]) for i in range(2,d+1))
    newton = min((Fraction(g[i]**2*i*(d-i),
                           g[i-1]*g[i+1]*(i+1)*(d-i+1))
                  for i in range(1,d) if g[i-1]*g[i+1]),default=Fraction(100))
    return ratio,newton

def shuffled_order(V):
    # Disjoint gates commute. Use alternate linear extensions for insertions.
    V = list(V)
    for _ in range(5*len(V)):
        i = rng.randrange(len(V)-1)
        if not V[i]&V[i+1]:
            V[i],V[i+1] = V[i+1],V[i]
    return tuple(V)

def extensions(V,quota):
    out = set()
    for _ in range(quota*4):
        A = shuffled_order(V)
        j = rng.randrange(len(V)+1)
        m = rng.choice(masks)
        if m in A[max(0,j-1):j+1]:
            continue
        out.add(A[:j]+(m,)+A[j:])
        if len(out)==quota:
            break
    return sorted(out)

parents = [
    (3,12,48,3,3,21), (3,28,36,24,24,13), (3,28,28,36,24,13),
    (3,28,44,28,36,13), (3,28,44,28,13,37)
]
assert evaluate(parents[3],True)[2]==(1,146,2659,9892,7043,400)
total = Counter()
first_nonreal = first_zero = None
last_best = None
for n in range(7,23):
    seen,pool = set(),[]
    batch = set()
    for V in parents:
        batch.update(extensions(V,26 if n<=12 else 14))
    for _ in range(50 if n<=12 else 24):
        seq = []
        for j in range(n):
            options = [m for m in masks if m not in seq[-2:]]
            seq.append(rng.choice(options))
        if len({m.bit_count() for m in seq})==2:
            batch.add(tuple(seq))
    batch = sorted(batch)
    rng.shuffle(batch)
    st = Counter()
    complete = True
    for V in batch:
        if monotonic()-start>252:
            complete = False
            break
        R = identify(V)
        if R in seen:
            continue
        seen.add(R)
        if not connected_nonplanar(V):
            continue
        ls,h,g = evaluate(V)
        s = sum(m.bit_count()-1 for m in V)
        if min(g)<0:
            print("NEGATIVE width, masks, canonical rows, L, h prefix, gamma",
                  W,V,R,ls,h,g,flush=True)
            raise SystemExit
        rr,dd = root_counts(g)
        st["tested"] += 1
        st["entries"] += len(g)-1
        st["zeros"] += g[1:].count(0)
        st["nonreal"] += int(rr<dd)
        if 0 in g[1:] and first_zero is None:
            first_zero = (V,ls,g)
            print("first connected zero",first_zero,flush=True)
        if rr<dd and first_nonreal is None:
            first_nonreal = (V,ls,g,rr,dd)
            print("first nonreal",first_nonreal,flush=True)
        ratio,newton = metrics(h,g)
        pool.append((ratio,newton,s,V,rr<dd))
    if pool:
        # Keep low relative coefficients and weak Newton margins separately,
        # stratified by degree parity and triple-gate density.
        parents = set()
        for parity in (0,1):
            for dense in (False,True):
                part = [r for r in pool if r[2]%2==parity and (2*(r[2]-n)>=n)==dense]
                if part:
                    parents.add(min(part)[3])
                    parents.add(min(part,key=lambda r:(not r[4],r[1],r[0],r[3]))[3])
        parents = sorted(parents)
        ratio,newton,s,V,_ = min(pool)
        last_best = V
        print("n",n,"degree range",(min(r[2] for r in pool),max(r[2] for r in pool)),
              dict(st),"min gamma_i/h_i",ratio,"at",V,
              "min normalized Newton ratio",min(r[1] for r in pool),
              "elapsed",round(monotonic()-start,1),flush=True)
    total.update(st)
    if not complete or not pool:
        break
print("distinct connected mixed nonplanar adaptive sample",dict(total),flush=True)
if last_best:
    ls,h,g = evaluate(last_best,True)
    print("deepest best: width, masks, exact L (including one symmetry check), h prefix, gamma",
          W,last_best,ls,h,g,flush=True)
```
