```python
from itertools import combinations
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
import networkx as nx
import numpy as np

edges = list(combinations(range(7), 2))
ei = {e:i for i,e in enumerate(edges)}
P = [()]
for v in range(7):
    bit = 1 << v
    P = [p for old in P for p in
         [old + (bit,)] + [old[:i] + (old[i] | bit,) + old[i+1:] for i in range(len(old))]]
P = sorted((tuple(sorted(p)) for p in P), key=lambda p:-len(p))
pid = {p:i for i,p in enumerate(P)}
n = len(P)
assert n == len(pid) == 877
rank = np.array([7-len(p) for p in P])
mask = [sum(1 << e for e,(u,v) in enumerate(edges)
            if any((b >> u) & (b >> v) & 1 for b in p)) for p in P]
m = np.array(mask, dtype=np.int32)
le = (m[:,None] & m[None,:]) == m[:,None]
step = np.tile(np.arange(n, dtype=np.int16), (21,1))
parent = {}
for i,p in enumerate(P):
    for b,c in combinations(p,2):
        j = pid[tuple(sorted([a for a in p if a != b and a != c] + [b|c]))]
        for u in range(7):
            if not ((b >> u) & 1): continue
            for v in range(7):
                if (c >> v) & 1:
                    e = ei[tuple(sorted((u,v)))]
                    step[e,i] = j
                    parent[j] = (i,e)
join = np.empty((n,n), dtype=np.int16)
join[:,0] = np.arange(n)
for j in range(1,n):
    i,e = parent[j]
    join[:,j] = step[e,join[:,i]]
assert np.array_equal(join, join.T)
assert np.array_equal(le, join == np.arange(n)[None,:])

def weights(k):
    W = np.zeros((1 << k,3), dtype=np.int64)
    for s in range(16):
        if s & (s << 1): continue
        d = ((1 << k)-1) ^ s
        for t in range(1 << k):
            if t & ~d == 0:
                W[t,s.bit_count()] += (-1)**((d^t).bit_count())
    return W
W4, W5 = weights(4), weights(5)
atlas = nx.graph_atlas_g()
freq, densefreq, graph_edges = Counter(), Counter(), Counter()
samples, full = {}, []
nh = ndh = connected = 0

def blocks(i):
    return tuple(tuple(v for v in range(7) if b & (1 << v)) for b in P[i])

for gi,graph in enumerate(atlas):
    if len(graph) != 7 or not nx.is_connected(graph): continue
    connected += 1
    es = sorted(ei[tuple(sorted(e))] for e in graph.edges())
    gm = sum(1 << e for e in es)
    cl = np.zeros(n, dtype=np.int16)
    chain = [0]
    for e in es:
        idx = np.flatnonzero(m & (1 << e))
        cl[idx] = step[e,cl[idx]]
        nxt = int(step[e,chain[-1]])
        if nxt != chain[-1]: chain.append(nxt)
    valid = cl == np.arange(n)
    hyps = np.flatnonzero(valid & (rank == 5))
    sizes = [(mask[h] & gm).bit_count() for h in hyps]
    if max(sizes) < 9: continue
    assert len(chain) == 7
    graph_edges[len(es)] += 1
    # Row F counts flags ending exactly at F, including the empty flag at bottom.
    ends = np.zeros((n,32), dtype=np.int64)
    ends[0,0] = 1
    for r in range(1,6):
        dst = np.flatnonzero(valid & (rank == r))
        src = np.flatnonzero(valid & (rank < r))
        b = 1 << (r-1)
        ends[dst,b:2*b] = le[np.ix_(src,dst)].T @ ends[src,:b]
    direct = ends.sum(axis=0) @ W5
    weighted = ends[:,:16] @ W4
    total = np.zeros(3, dtype=np.int64)
    for h,size in zip(hyps,sizes):
        nh += 1
        ndh += size >= 9
        ids = np.flatnonzero(valid & le[:,h])
        S = (join[np.ix_(ids,ids)] != h) @ weighted[ids]
        assert S.min() >= 0
        xh = next(i for i in reversed(chain) if le[i,h])
        total += S[np.searchsorted(ids,xh)]
        for x,row in zip(ids,S.tolist()):
            p = tuple(row)
            freq[p] += 1
            if size >= 9: densefreq[p] += 1
            if p not in samples: samples[p] = (gi,int(h),int(x),size)
    assert np.array_equal(total,direct), (gi,total,direct)
    a,b,c = map(int,total)
    full.append((b*b-4*a*c, gi, (a,b,c)))
    if len(es) == 21: assert (a,b,c) == (720,11498,14424)
assert connected == 853

def witness(p):
    gi,h,x,size = samples[p]
    return (gi,sorted(tuple(sorted(e)) for e in atlas[gi].edges()),blocks(h),blocks(x),size)

# Compare algebraic endpoints by disjoint rational bins. In the case
# of equal bins require equality of the canonical exact endpoints.
K = 10**20
def rational(a,b):
    f = Fraction(a,b)
    return (K*f.numerator//f.denominator, str(f))
def interval(p):
    a,b,c = p
    if not c:
        return (rational(a,b), (K**2,"infinity")) if b else None
    d = b*b-4*a*c
    if d <= 0 or not b: return None
    z = isqrt(d)
    if z*z == d: return rational(b-z,2*c), rational(b+z,2*c)
    z = isqrt(d*K*K)
    g = gcd(gcd(a,b),c)
    key = (a//g,b//g,c//g)
    return (((b*K-z-1)//(2*c), (key,"lower")), ((b*K+z)//(2*c), (key,"upper")))

print("connected, qualifying, qualifying by edge count:", connected,len(full),sorted(graph_edges.items()))
print("hyperplanes, dense hyperplanes:",nh,ndh)
def summary(counts,label):
    nz = [p for p in counts if any(p)]
    ev = lambda p,k: k*k*p[0]-k*p[1]+p[2]
    print(label,"all HX, zero HX, distinct nonzero:",sum(counts.values()),counts[(0,0,0)],len(nz))
    for k in (6,9,10):
        best = max(nz,key=lambda p:ev(p,k))
        print("q=1/"+str(k),"negative/zero/positive nonzero HX:",
              [sum(counts[p] for p in nz if ((ev(p,k)>0)-(ev(p,k)<0)) == s) for s in (-1,0,1)],
              "max scaled, triple:",ev(best,k),best)
        if k == 9: print("1/9 extremizer:",witness(best))
    good = {p:interval(p) for p in nz}
    empty = [p for p,I in good.items() if I is None]
    print("empty negativity intervals:",len(empty),empty[:2])
    if empty: return
    for side,extreme in ((0,max),(1,min)):
        tick = extreme(I[side][0] for I in good.values())
        ties = [p for p,I in good.items() if I[side][0] == tick]
        assert len({good[p][side][1] for p in ties}) == 1
        p = ties[0]
        print(("sharp lower","sharp upper")[side],good[p][side][1],"triple, witness:",p,witness(p))
summary(freq,"all H")
summary(densefreq,"dense H only")
print("full G: distinct, minimum A/B/C:",len({p for _,_,p in full}),
      [min(p[i] for _,_,p in full) for i in range(3)])
print("minimum discriminant, atlas ID, triple:",min(full))
print("minimum-discriminant graph edges:",sorted(atlas[min(full)[1]].edges()))
print("full discriminants negative/zero/positive:",
      [sum(((d>0)-(d<0)) == s for d,_,_ in full) for s in (-1,0,1)])
for d,gi,p in full:
    if d < 0:
        a,b,c = p
        print("COUNTEREXAMPLE:",sorted(atlas[gi].edges()),p,
              "H* ascending:",[a,5*a+b,10*a+3*b+c,10*a+3*b+c,5*a+b,a],"D:",d)
        break
```
