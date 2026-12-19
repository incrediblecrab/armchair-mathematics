```python
import numpy as np
from collections import Counter
from functools import lru_cache
from time import monotonic

N, n = 4030387200, 2058
V = np.arange(256, dtype=np.uint16)
X = np.array([(V >> (2*i)) & 3 for i in range(4)], dtype=np.uint8)
M = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
S = np.array([sum(M[a,X[i]].astype(np.uint16) << (2*i) for i in range(4))
              for a in range(4)], dtype=np.uint8)
sq = sum(M[X[i],X[i]].astype(np.uint16) << (2*i) for i in range(4)).astype(np.uint8)
Q = M[X[0],X[1]] ^ M[X[2],X[3]]
line = S[1:].min(axis=0)
def linear(g):
    return S[X[0],g[0]] ^ S[X[1],g[1]] ^ S[X[2],g[2]] ^ S[X[3],g[3]]
def pts(vs):
    return tuple(sorted({int(line[v]) for v in vs if v}))
bases = [(pts(range(1,16)),pts(range(16,256,16))),
         pts(np.flatnonzero(Q==0)),
         (1,)+pts([a^(b<<4) for a in range(4) for b in range(4)]),
         tuple(v for v in range(1,256) if not v & 170)]
def act(t,x,k):
    if k==0:
        return tuple(sorted(tuple(sorted(int(line[t[v]]) for v in part)) for part in x))
    if k==1:
        return tuple(sorted(int(line[t[v]]) for v in x))
    if k==2:
        return (int(line[t[x[0]]]),)+tuple(sorted(int(line[t[v]]) for v in x[1:]))
    return tuple(sorted(int(t[v]) for v in x))
hg = [linear(v) for v in ([103,147,37,183],[166,238,91,97],[174,141,94,33])] + [sq]
objects, indices, offsets = [], [], []
off = 1
for k,b in enumerate(bases):
    orb, ix = [b], {b:0}
    for x in orb:
        for t in hg:
            y = act(t,x,k)
            if y not in ix:
                ix[y] = len(orb)
                orb.append(y)
    assert len(orb)==[136,136,425,1360][k]
    objects.append(orb); indices.append(ix); offsets.append(off)
    off += len(orb)
def lift(t):
    return np.array([0]+[offsets[k]+indices[k][act(t,x,k)]
                         for k,orb in enumerate(objects) for x in orb], np.uint16)
H = np.array([lift(t) for t in hg])
# K is the stabilizer in H of the decomposition numbered 1.
# Its socle is A5 x A5; Aut(soc K) = S5 wr S2, containing K with index 2.
kg = [linear(v) for v in ([1,5,16,64],[1,6,16,64],[5,4,16,64],
                          [9,4,16,64],[16,64,1,4])] + [sq]
K = np.array([lift(t) for t in kg])
assert np.all(K[:,0]==0) and np.all(K[:,1]==1)
partial = ((sq & 15) | (V & 240)).astype(np.uint8)
assert np.array_equal(partial[partial], V)
twists = [K, np.array([lift(partial[t[partial]]) for t in kg])]
# For a possible flip t of (0,1), search both induced automorphisms of K
# modulo inner automorphisms. Both square to 1, and Z(K)=1.
seen = np.zeros(n,bool)
O, trees = [], []
oid, loc = np.empty(n,int), np.empty(n,int)
for a in range(n):
    if seen[a]: continue
    orb, tree = [a], []
    seen[a] = True
    for i,x in enumerate(orb):
        for j,p in enumerate(K):
            y = int(p[x])
            if not seen[y]:
                seen[y] = True
                tree.append((i,j))
                orb.append(y)
    u = np.array(orb,np.uint16)
    oid[u] = len(O); loc[u] = np.arange(len(u))
    O.append(u); trees.append(tree)
print("K orbit sizes:", [len(o) for o in O], flush=True)

I = np.arange(n,dtype=np.uint16)
rng = np.random.default_rng(20261205)
tests = []
for _ in range(12):
    w = I
    for j in rng.integers(len(H),size=15):
        w = H[j,w]
    tests.append(w)
def passes(p):
    # For each sampled word, Lagrange gives an exact rejection criterion.
    z, b, e = I, p, 2*N
    while e:
        if e & 1: z = b[z]
        e >>= 1
        if e: b = b[b]
    return np.array_equal(z,I)
deadline = monotonic()+210
for twist,T in enumerate(twists):
    options = [[] for _ in O]
    for i,u in enumerate(O):
        starts = np.concatenate([o for o in O if len(o)==len(u)])
        maps = np.empty((len(u),len(starts)),np.uint16)
        maps[0] = starts
        for r,(s,j) in enumerate(trees[i],1):
            maps[r] = T[j,maps[s]]
        good = np.ones(len(starts),bool)
        for j,p in enumerate(K):
            good &= (maps[loc[p[u]]] == T[j,maps]).all(axis=0)
        for col in np.flatnonzero(good):
            m = maps[:,col].copy()
            j = int(oid[m[0]])
            if ((i==oid[0]) != (j==oid[1]) or
                (i==oid[1]) != (j==oid[0])): continue
            if i==j and not np.array_equal(m[loc[m]],u): continue
            inv = u[np.argsort(loc[m])]
            options[i].append((j,m,inv))
    full = (1<<len(O))-1
    @lru_cache(None)
    def count(mask):
        if not mask: return 1
        i = (mask & -mask).bit_length()-1
        return sum(count(mask & ~(1<<i) & ~(1<<j)) for j,_,_ in options[i]
                   if mask & (1<<j))
    total = count(full)
    print("twist",twist,"involutions interchanging 0 and 1:",total,flush=True)
    if not total: continue
    t = np.empty(n,np.uint16)
    tested = survivors = 0
    def search(mask):
        global tested,survivors
        if tested>=40000 or (tested%32==0 and monotonic()>deadline): return False
        if not mask:
            tested += 1
            if all(passes(t[w]) for w in tests):
                survivors += 1
                print("surviving flip: twist, images of K-orbit roots =",twist,
                      [int(t[o[0]]) for o in O],flush=True)
            return True
        i = (mask & -mask).bit_length()-1
        for j,m,inv in options[i]:
            rest = mask & ~(1<<i) & ~(1<<j)
            if mask & (1<<j) and count(rest):
                t[O[i]] = m
                if i!=j: t[O[j]] = inv
                if not search(rest): return False
        return True
    complete = search(full)
    print("twist, tested, survivors, exhaustive:",twist,tested,survivors,complete,flush=True)
```
