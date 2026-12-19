```python
import itertools as it
import math
import time
from collections import Counter
from functools import lru_cache

import networkx as nx
import numpy as np

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(a,b):
    return ix[tuple(sorted((a,b)))]

# Census all completions, not just one SAT completion per five-unit skeleton.
# With five units, an original odd obstruction of length <=7 uses at most
# three nonunits. A best-class obstruction of cost <=4 uses at most two.
def cycles(path):
    a,b = path[0],path[-1]
    if len(path)>=3 and a in G[b] and path[1]<b:
        yield tuple(edge(i,j) for i,j in zip(path,path[1:]+path[:1]))
    if len(path)<7:
        for j in G[b]:
            if j>a and j not in path:
                yield from cycles(path+[j])
C = [sum(1<<i for i in c) for a in G for c in cycles([a])]
autos = [[1<<edge(f[a],f[b]) for a,b in E]
         for f in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
seen = set()
reps = []
for inds in it.combinations(range(30),5):
    U = sum(1<<i for i in inds)
    if U not in seen:
        orbit = {sum(f[i] for i in inds) for f in autos}
        seen.update(orbit)
        reps.append((U,len(orbit)))
assert len(seen)==math.comb(30,5)
del seen

@lru_cache(None)
def table(k,r,best):
    tab = np.empty((3,)*r,dtype=np.int64)
    for t in it.product(range(3),repeat=r):
        val = [100,100]
        val[k%2] = 0 if best else k
        for x in t:
            p = 1+x
            a,b = 2*p,(8 if best else 9)-2*p
            h,j = val
            val = [min(h+a,j+b),min(j+a,h+b)]
        tab[t] = val[1] >= (5 if best else 9)
    return tab

def indices(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits -= b

def constraints(U):
    base,extra = {},{}
    for c in C:
        non = c & ~U
        r = non.bit_count()
        k = c.bit_count()-r
        for best,F in ((False,base),(True,extra)):
            if (best and 2*r>4) or (not best and k+2*r>7):
                continue
            t = table(k,r,best)
            if np.all(t):
                continue
            scope = tuple(indices(non))
            F[scope] = F.get(scope,1) & t
    return base,extra

def count(U,F):
    # Bucket elimination. Each factor counts assignments of a disjoint set
    # of eliminated edges; all entries and intermediate sums fit in int64.
    if () in F and not F[()]:
        return 0
    variables = set(indices(((1<<30)-1)^U))
    dom = {i:np.arange(3) for i in variables}
    for scope,t in F.items():
        if len(scope)==1:
            dom[scope[0]] = np.flatnonzero(t)
    factors = []
    for scope,t in F.items():
        if len(scope)<2:
            continue
        a = t[np.ix_(*(dom[i] for i in scope))]
        if not np.any(a):
            return 0
        if not np.all(a):
            factors.append((scope,a))
    scalar = 1
    while variables:
        nb = {v:set() for v in variables}
        for sc,a in factors:
            for v in sc:
                nb[v].update(sc)
        v = min(variables,key=lambda i:(math.prod(len(dom[j]) for j in nb[i]),len(nb[i]),i))
        variables.remove(v)
        bag = sorted(nb[v])
        if not bag:
            scalar *= len(dom[v])
            continue
        val = 1
        keep = []
        for sc,a in factors:
            if v not in sc:
                keep.append((sc,a))
            else:
                val = val*a.reshape(tuple(len(dom[j]) if j in sc else 1 for j in bag))
        out = val.sum(axis=bag.index(v),dtype=np.int64)
        if not np.any(out):
            return 0
        bag.remove(v)
        if bag:
            keep.append((tuple(bag),out))
        else:
            scalar *= int(out)
        factors = keep
    return scalar

def check(U,p,best):
    u,v = np.array(E).T
    unit = np.array([i in U for i in range(30)])
    pp = np.full(30,4)
    pp[~unit] = p
    a = 2*pp
    b = (8 if best else 9)-2*pp
    d = np.full((24,24),100)
    np.fill_diagonal(d,0)
    for x in (0,12):
        for y,w in ((x,a),(12-x,b)):
            d[u+x,v+y] = w
            d[v+x,u+y] = w
    for j in range(24):
        d = np.minimum(d,d[:,j,None]+d[j,None,:])
    return int(d[np.arange(12),np.arange(12)+12].min()) >= (5 if best else 9)

rng = np.random.default_rng(8635)
stats = Counter()
by = Counter()
largest = None
for j,(U,n) in enumerate(reps):
    if time.monotonic()-start>247:
        break
    F,X = constraints(U)
    FX = dict(F)
    for sc,t in X.items():
        FX[sc] = FX.get(sc,1) & t
    if j%97==0:
        ids = list(indices(((1<<30)-1)^U))
        for _ in range(20):
            p = rng.integers(1,4,len(ids))
            d = dict(zip(ids,p-1))
            for best,Z in ((False,F),(True,X)):
                accept = all(t[tuple(d[i] for i in sc)] for sc,t in Z.items())
                assert bool(accept)==check(set(indices(U)),p,best)
        # Compare elimination with brute force on a 6-dimensional slice.
        fixed = rng.integers(0,3,len(ids)-6)
        H = dict(FX)
        for i,x in zip(ids[6:],fixed):
            H[i,] = H.get((i,),1) & (np.arange(3)==x)
        brute = 0
        for t in it.product(range(3),repeat=6):
            d = dict(zip(ids,(*t,*fixed)))
            brute += all(a[tuple(d[i] for i in sc)] for sc,a in FX.items())
        assert count(U,H)==brute
    a = count(U,F)
    b = count(U,FX) if a else 0
    assert 0<=b<=a<=3**25
    stats["skeleton orbits"] += 1
    stats["labeled skeletons"] += n
    stats["eligible profiles"] += n*a
    stats["eligible, certified six cuts"] += n*b
    stats["eligible, all four-class partitions impossible"] += n*(a-b)
    label = "ineligible" if not a else "mixed" if 0<b<a else "all feasible" if b else "all impossible"
    by[label,"orbits"] += 1
    by[label,"labeled"] += n
    if a and (largest is None or (a-b)*largest[1] > largest[0]*a):
        largest = (a-b,a,tuple(indices(U)))
    if (j+1)%300==0:
        print("progress",j+1,round(time.monotonic()-start,1),flush=True)
print("completed",stats["skeleton orbits"]==len(reps),"counts",dict(stats),
      "skeleton types",dict(by),"largest fatal fraction (numerator,denominator,unit edges)",largest,
      "seconds",round(time.monotonic()-start,2),flush=True)
```
