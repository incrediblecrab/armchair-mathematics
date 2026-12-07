```python
from itertools import permutations, product
from collections import Counter
import numpy as np

# Extend beyond the prescribed symmetry; do not assume any height symmetry.
v = [1 << i for i in range(6)] + [63 ^ (1 << i) for i in range(6)] + [63]
E, tip = 8191, 4096
span = [1] * 8192
rank = [0] * 8192
cl = [0] * 8192
for m in range(8192):
    if m:
        b = m & -m
        s = span[m ^ b]
        u = v[b.bit_length()-1]
        if not (s >> u) & 1:
            h = s
            while h:
                j = h & -h
                s |= 1 << ((j.bit_length()-1) ^ u)
                h ^= j
        span[m] = s
    rank[m] = span[m].bit_count().bit_length()-1
    cl[m] = sum(1 << i for i,u in enumerate(v) if sbit := False) if False else sum(
        1 << i for i,u in enumerate(v) if (span[m] >> u) & 1)
fl = [m for m in range(8192) if cl[m] == m]
ix = {f:i for i,f in enumerate(fl)}
lev = [[f for f in fl if rank[f] == k] for k in range(7)]
F = lev[4]
n = len(F)
ix4 = np.full(8192, -1, dtype=np.int32)
ix4[F] = np.arange(n)
fm = np.array(fl, dtype=np.int32)
fx = np.full(8192, -1, dtype=np.int32)
fx[fm] = np.arange(len(fl))
ca = np.array(cl)
tipmask = sum(1 << i for i,f in enumerate(F) if f & tip)
allmask = (1 << n)-1

# On [X=Fi meet Fj,E], the disjoint demands from Fi,Fj imply
# z(X)>=4+4-7=1. Rank-one heights vanish; rank(X)<=2 by linear algebra.
adj0 = [sum(1 << j for j,g in enumerate(F) if cl[f|g] == E) for f in F]
adj = [sum(1 << j for j,g in enumerate(F)
           if cl[f|g] == E and rank[f&g] == 2) for f in F]

blocks = {}
for p in fl:
    d = rank[p]
    if d <= 4:
        for b in lev[d+2]:
            if not p & ~b:
                c = [ix[g] for g in lev[d+1] if not (p & ~g or g & ~b)]
                blocks.setdefault(len(c), []).append([ix[p],ix[b],*c])
blocks = [np.array(t,dtype=np.int32) for t in blocks.values()]

def bounds(q):
    lo = np.zeros(len(fl), dtype=np.int32)
    hi = np.array([max(0,rank[f]-1) for f in fl], dtype=np.int32)
    for j,f in enumerate(q):
        marked = (fm & f) == f
        lo[marked] = hi[marked] = 4
        for g in q[:j]:
            lo[ix[f&g]] = 1
    lo[-1] = hi[-1] = 7
    while True:
        l,h = lo.copy(),hi.copy()
        for arr in blocks:
            p,b,c = arr[:,0],arr[:,1],arr[:,2:]
            k = c.shape[1]-1
            s = l[c].sum(axis=1)
            np.maximum.at(lo,b,s-k*h[p])
            np.maximum.at(lo,p,(s-h[b]+k-1)//k)
            np.minimum.at(hi,c,(h[b]+k*h[p]-s)[:,None]+l[c])
        if np.any(lo>hi):
            return None
        if np.array_equal(l,lo) and np.array_equal(h,hi):
            return lo,hi

ws = np.array([w for w in product(range(3),repeat=4) if 1 in w],dtype=np.int32)
value = np.array([[(i >> j)&1 for j in range(4)] for i in range(16)]) @ ws.T
cap = np.zeros((65536,len(ws)),dtype=np.int8)
for i in range(16):
    t = 1 << i
    cap[t:2*t] = np.maximum(cap[:t], value[i])
def anchor(q,lo,hi):
    p = fm[:-1]
    meet = p[:,None] & q
    outside = ca[p[:,None] | q] & ~p[:,None]
    patterns = np.zeros((len(p),13),dtype=np.int32)
    for j in range(4):
        patterns |= (((outside[:,j,None] >> np.arange(13)) & 1) << j)
    mu = cap[np.bitwise_or.reduce(1 << patterns,axis=1)].astype(np.int32)
    same = meet == p[:,None]
    coef = mu - same.astype(np.int32) @ ws.T
    excess = (4*ws.sum(axis=1)-7*mu
              + np.where(coef>=0,lo[:-1,None],hi[:-1,None])*coef
              - np.where(same,0,hi[fx[meet]]) @ ws.T)
    if excess.max() > 0:
        a,b = np.unravel_index(excess.argmax(),excess.shape)
        return int(p[a]),tuple(map(int,ws[b])),int(mu[a,b]),int(excess[a,b])
    return None

def stabilizer(root):
    # Permute legs and swap the members of any even set of legs.
    # These are invertible binary linear maps fixing the tip.
    out = []
    A = np.array(F,dtype=np.int32)
    for pi in permutations(range(6)):
        tr = np.array([sum(1 << pi[i] for i in range(6) if x >> i & 1)
                       for x in range(64)],dtype=np.int32)
        l,h = tr[A&63],tr[(A>>6)&63]
        if (l[root]|h[root]) != ((F[root]|(F[root]>>6)) & 63):
            continue
        for swap in range(64):
            if swap.bit_count()%2:
                continue
            u = (l^h)&swap
            moved = (l^u) | ((h^u)<<6) | (A&tip)
            if moved[root] == F[root]:
                out.append(ix4[moved])
    return np.array(out)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def triangles(root,allowed,graph):
    nbr = graph[root] & allowed
    for i in bits(nbr):
        ni = nbr & graph[i] & ~((2 << i)-1)
        for j in bits(ni):
            yield i,j,ni & graph[j] & ~((2 << j)-1)

raw = Counter()
result = Counter()
orbct = Counter()
left = []
examples = {}
for rootflat in (15, tip|7|(7<<6)):
    root = F.index(rootflat)
    tr = bool(rootflat & tip)
    G = stabilizer(root)
    assert G.shape == ((1152 if tr else 96),n) and np.min(G)>=0
    allowed = allmask if tr else (allmask ^ tipmask)
    rooted = Counter()
    for i,j,ks in triangles(root,allowed,adj0):
        k0 = int(tr) + bool(F[i]&tip) + bool(F[j]&tip)
        rooted[k0] += (ks & ~tipmask).bit_count()
        rooted[k0+1] += (ks & tipmask).bit_count()
    for k,x in rooted.items():
        if x:
            factor,div = (20,k) if tr else (240,4)
            assert x*factor % div == 0
            raw[k] += x*factor//div

    seen = set()
    sub = Counter()
    for i,j,ks in triangles(root,allowed,adj):
        for k in bits(ks):
            key = (i*n+j)*n+k
            if key in seen:
                continue
            images = np.sort(G[:,[i,j,k]],axis=1)
            orbit = set(((images[:,0]*n+images[:,1])*n+images[:,2]).tolist())
            seen.update(orbit)
            q = tuple(sorted((rootflat,F[i],F[j],F[k])))
            nt = sum(bool(f & tip) for f in q)
            lh = bounds(q)
            cert = None if lh is None else anchor(np.array(q),*lh)
            verdict = 'gap2' if lh is None else 'anchor' if cert else 'left'
            sub[nt,verdict] += len(orbit)
            orbct[nt,verdict] += 1
            examples.setdefault((nt,verdict),(q,cert))
            if verdict == 'left':
                left.append(q)
    for (k,verdict),x in sub.items():
        factor,div = (20,k) if tr else (240,4)
        assert x*factor%div == 0
        result[k,verdict] += x*factor//div

print('all pairwise-spanning labelled quadruples, by #tip flats:',sorted(raw.items()))
print('labelled after rank-two intersection filter:',sorted(result.items()))
print('root-stabilizer orbit counts after filter:',sorted(orbct.items()))
print('examples:',examples)
print('remaining representatives:',len(left),left[:100])
```
