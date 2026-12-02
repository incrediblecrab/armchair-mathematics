```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import chain, combinations, permutations, product
from math import comb, gcd, prod
import networkx as nx
import numpy as np

def canon(R):
    @lru_cache(None)
    def depth(v):
        return 0 if not v else 1 + max(map(depth, R[v-1]))
    levels = defaultdict(list)
    for v in range(1, len(R)+1):
        levels[depth(v)].append(v)
    label = [0]*(len(R)+1)
    def rec(j, first):
        groups = defaultdict(list)
        for v in levels[j]:
            groups[tuple(sorted(label[p] for p in R[v-1]))].append(v)
        keys = sorted(groups)
        prefix = tuple(p for p in keys for _ in groups[p])
        if j == len(levels):
            return prefix
        best = None
        for perm in product(*(permutations(groups[p]) for p in keys)):
            for idx, v in enumerate(chain.from_iterable(perm), first):
                label[v] = idx
            rest = rec(j+1, first+len(prefix))
            if best is None or rest < best:
                best = rest
        return prefix + best
    return rec(1,1)

def rev(R):
    n = len(R)
    out = [[] for _ in range(n+1)]
    for v,row in enumerate(R,1):
        for p in row:
            out[p].append(n+1-v)
    return canon(tuple(tuple(out[v]+[0]*(len(R[v-1])-len(out[v])))
                       for v in range(n,0,-1)))

def word(R, w=6):
    owners = [0]*w
    gates = []
    for v,row in enumerate(R,1):
        mask = 0
        for p in row:
            i = owners.index(p)
            owners[i] = v
            mask |= 1<<i
        gates.append(mask)
    return tuple(gates), owners

def edges(R,w=6):
    t = len(R)+1
    return ([(p,v) for v,row in enumerate(R,1) for p in row]
            + [(p,t) for p in word(R,w)[1]])

def extend(R):
    owner = sorted(word(R)[1])
    for b in (2,3):
        for row in set(combinations(owner,b)):
            yield canon(R+(row,))

def refinements(R):
    # Cut any 2 or 3 distinct edges admitting a common topological cut.
    # This includes insertions not seen in a fixed ordering of independent gates.
    n = len(R)
    anc = [1]
    for v,row in enumerate(R,1):
        a = 1<<v
        for p in row:
            a |= anc[p]
        anc.append(a)
    E = tuple(sorted(edges(R)))
    for b in (2,3):
        for cut in set(combinations(E,b)):
            if any((anc[p]>>q)&1 for p,_ in cut for _,q in cut):
                continue
            rows = list(R)
            for p,q in cut:
                if q <= n:
                    row = list(rows[q-1])
                    row[row.index(p)] = n+1
                    rows[q-1] = tuple(row)
            F = canon(tuple(rows)+(tuple(p for p,_ in cut),))
            yield min(F,rev(F))

def comps(k,w):
    if w == 1:
        yield (k,)
    else:
        for i in range(k+1):
            for x in comps(k-i,w-1):
                yield (i,)+x

@lru_cache(None)
def X(w,k):
    return np.array(tuple(comps(k,w)),dtype=np.int64)

@lru_cache(None)
def groups(w,k,m):
    x = X(w,k)
    key = np.zeros(len(x),dtype=np.int64)
    for i in range(w):
        if not (m>>i)&1:
            key = key*(k+1)+x[:,i]
    order = np.argsort(key,kind="stable")
    starts = np.r_[0,1+np.flatnonzero(np.diff(key[order]))]
    ids = np.empty_like(order)
    ids[order] = np.repeat(np.arange(len(starts)),np.diff(np.r_[starts,len(x)]))
    return order,starts,ids

@lru_cache(12000)
def transfer(w,k,V,big):
    if not V:
        return np.ones(len(X(w,k)),dtype=object if big else np.int64)
    a = transfer(w,k,V[:-1],big)
    order,starts,ids = groups(w,k,V[-1])
    return np.add.reduceat(a[order],starts)[ids]

def calc(R):
    w = max(4,sum(row.count(0) for row in R))
    V = word(R,w)[0]
    s = sum(len(row)-1 for row in R)
    ls = [1]
    for k in range(1,s//2+1):
        bound = comb(k+w-1,w-1)*prod(comb(k+m.bit_count()-1,m.bit_count()-1) for m in V)
        ls.append(int(transfer(w,k,V,bound>=2**63).sum()))
    h = tuple(sum((-1)**i*comb(w+s,i)*ls[j-i] for i in range(j+1))
              for j in range(len(ls)))
    g = []
    for j in range(len(h)):
        g.append(h[j]-sum(comb(s-2*a,j-a)*v for a,v in enumerate(g)))
    return w,V,tuple(ls),h,tuple(g)

@lru_cache(None)
def distinct_real(g):
    # Integer Sturm sequence. Return (distinct real roots, total distinct roots).
    p = list(g)
    while p[-1] == 0:
        p.pop()
    d = len(p)-1
    if not d:
        return 0,0
    q = [i*p[i] for i in range(1,d+1)]
    signs = []
    def add(f):
        signs.append((1 if f[-1]>0 else -1, len(f)-1))
    add(p)
    while q:
        add(q)
        r = p[:]
        lc = abs(q[-1])
        sign = 1 if q[-1]>0 else -1
        while len(r)>=len(q):
            a = r[-1]*sign
            k = len(r)-len(q)
            r = [v*lc for v in r]
            for j,u in enumerate(q):
                r[j+k] -= a*u
            while r and not r[-1]:
                r.pop()
            if r:
                c = gcd(*r)
                if c>1:
                    r = [v//c for v in r]
        p,q = q,[-v for v in r]
    def variations(x):
        return sum(a!=b for a,b in zip(x,x[1:]))
    minus = [a*(-1)**b for a,b in signs]
    plus = [a for a,b in signs]
    return variations(minus)-variations(plus), d-signs[-1][1]

def component_degrees(R):
    par = list(range(len(R)+1))
    def root(i):
        while par[i]!=i:
            i = par[i]
        return i
    for v,row in enumerate(R,1):
        for p in row:
            if p:
                par[root(p)] = root(v)
    ds = Counter()
    for v,row in enumerate(R,1):
        ds[root(v)] += len(row)-1
    return tuple(sorted(ds.values()))

seeds = set()
best = {}
def inspect(R, stats, base):
    w,V,ls,h,g = calc(R)
    if min(g)<0:
        print("NEGATIVE",R,w,V,ls,h,g,flush=True)
        raise SystemExit
    stats["classes"] += 1
    stats["entries"] += len(g)-1
    rr,dd = distinct_real(g)
    if rr!=dd:
        if not stats["nonreal"]:
            print("non-real-rooted example",R,w,V,ls,h,g,(rr,dd),flush=True)
        stats["nonreal"] += 1
    degs = component_degrees(R)
    cutoff = sum(d//2 for d in degs)
    forced = len(g)-1-cutoff
    assert g[cutoff+1:] == (0,)*forced
    stats["join_forced_zeros"] += forced
    extra = g[1:cutoff+1].count(0)
    if extra and not stats["unexplained_zeros"]:
        print("first zero not explained by component parity",R,degs,g,flush=True)
    stats["unexplained_zeros"] += extra
    if not base or len(R)<5 or len(set(map(len,R)))!=2:
        return
    G = nx.Graph()
    G.add_edges_from(edges(R))
    if nx.check_planarity(G)[0]:
        return
    stats["mixed_nonplanar"] += 1
    if len(degs)==1:
        stats["mixed_nonplanar_connected"] += 1
    if 0 in g[2:] or rr!=dd:
        seeds.add(R)
    if len(degs)==1 and len(g)>=3:
        s=sum(degs)
        score,i = min((Fraction(g[i],h[i]),i) for i in range(2,len(g)))
        key = (len(R),s)
        item = (score,R,i,w,V,ls,g)
        if key not in best or item<best[key]:
            best[key]=item

level = {()}
base_stats = Counter()
for n in range(1,7):
    level = {F for R in level for F in extend(R)}
    st = Counter()
    for R in level:
        if R<=rev(R):
            inspect(R,st,True)
    base_stats.update(st)
    print("exhaustive",n,dict(st),flush=True)
print("exhaustive total",dict(base_stats),flush=True)
for k,(score,R,i,w,V,ls,g) in sorted(best.items()):
    seeds.add(R)
    print("connected seed (n,s), gamma_i/h_i, i, w, masks, gamma",k,score,i,w,V,g,flush=True)
print("number of seeds",len(seeds),flush=True)
sample = {F for R in seeds for F in refinements(R)}
st = Counter()
for F in sorted(sample):
    inspect(F,st,False)
print("all single-gate insertions of seeds, at width 6; distinct by final length",
      dict(Counter(map(len,sample))),"stats",dict(st),flush=True)
```
