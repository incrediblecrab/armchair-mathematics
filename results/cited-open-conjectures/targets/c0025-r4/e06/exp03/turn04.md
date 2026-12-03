```python
import base64
from pathlib import Path
from itertools import product
from collections import Counter
import numpy as np

M = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
V = np.array(list(product(range(4), repeat=6)), dtype=np.uint8)
w = 4**np.arange(5,-1,-1)
def canon(v):
    return np.minimum.reduce([M[t,v] @ w for t in (1,2,3)])
codes = np.unique(canon(V[1:]))
V = V[codes]
def perm(v):
    return np.searchsorted(codes,canon(v)).astype(np.int32)
P = [perm(V[:,[1,2,0,4,5,3]])]
for t in (1,2):
    v = V.copy()
    v[:,0] ^= M[t,V[:,1]]
    v[:,4] ^= M[t,V[:,3]]
    P.append(perm(v))
P.append(perm(V[:,[3,4,5,0,1,2]]))
v = V.copy()
v[:,0] ^= V[:,3]
v[:,4] ^= V[:,2]
v[:,5] ^= V[:,1]
P.append(perm(v))
F = perm(M[V,V])

def orbit(gs,seed):
    row = [seed]
    seen = {seed}
    for x in row:
        for g in gs:
            y = int(g[x])
            if y not in seen:
                row.append(y)
                seen.add(y)
    return np.array(row,dtype=np.int32)

path = Path("suz_local_actions.npz")
if path.exists():
    with np.load(path,allow_pickle=False) as z:
        seed = z["seed"]
else:
    rng = np.random.default_rng(20261202)
    pool = [P[i%5].copy() for i in range(24)]
    def draw():
        for _ in range(12):
            i,j = map(int,rng.choice(24,size=2,replace=False))
            pool[i] = pool[i][pool[j]]
        return pool[int(rng.integers(24))]
    for _ in range(80):
        draw()
    for _ in range(1200):
        a,b = draw(),draw()
    seed = orbit([a,b],0)
    if len(seed) == 840:
        seed = np.setdiff1d(np.arange(1365),seed)
assert len(seed) == 525
print("Packed 525-set (numpy packbits, base85):",
      base64.b85encode(np.packbits(np.isin(np.arange(1365),seed))).decode())

def induced(seed,deg):
    rows = [np.sort(np.array(seed,dtype=np.int32))]
    ids = {rows[0].tobytes():0}
    out = [[] for _ in P]
    for row in rows:
        for g,col in zip(P,out):
            r = np.sort(g[row])
            k = r.tobytes()
            if k not in ids:
                assert len(rows) < deg
                ids[k] = len(rows)
                rows.append(r)
            col.append(ids[k])
    assert len(rows) == deg
    field = [ids[np.sort(F[row]).tobytes()] for row in rows]
    return np.array(out,dtype=np.int32), np.array(field,dtype=np.int32)

A,FA = induced(seed,416)
line = perm(np.array([[a,0,0,0,b,0] for a,b in
                      [(1,t) for t in range(4)]+[(0,1)]],dtype=np.uint8))
L,FL = induced(line,1365)
n = 1782
e = np.arange(n,dtype=np.int32)
Q = np.column_stack((np.zeros(5,dtype=np.int32),1+A,417+L))
outer = np.r_[0,1+FA,417+FL].astype(np.int32)

def transversal(gs,base):
    pts = [base]
    ix = {base:0}
    reps = [e]
    for j,x in enumerate(pts):
        for g in gs:
            y = int(g[x])
            if y not in ix:
                ix[y] = len(pts)
                pts.append(y)
                reps.append(g[reps[j]])
    return np.array(pts),np.array(reps),ix

def rooted(gs,base):
    pts,reps,ix = transversal(gs,base)
    inv = np.argsort(reps,axis=1).astype(np.int32)
    rng = np.random.default_rng(base)
    st = []
    for _ in range(32):
        j = int(rng.integers(len(pts)))
        g = gs[int(rng.integers(len(gs)))]
        s = inv[ix[int(g[pts[j]])]][g[reps[j]]]
        if np.any(s != e):
            st.append(s)
    seen = np.zeros(n,dtype=bool)
    orbs = []
    for x in range(n):
        if not seen[x]:
            o = orbit(st,x)
            seen[o] = True
            orbs.append(o)
    return reps,st,orbs

adj = np.zeros((n,n),dtype=bool)
adj[0,1:417] = True
for base in (1,417):
    reps,st,oo = rooted(Q,base)
    print("Root",base,"suborbits:",[(int(o[0]),len(o)) for o in oo])
    if base == 1:
        J,orbs = st,oo
        neighbors = np.concatenate([o for o in oo if o[0] == 0 or
                                    len(o)==100 or (o[0]>=417 and len(o)==315)])
    else:
        neighbors = np.concatenate([o for o in oo if len(o) in (96,320)])
    assert len(neighbors) == 416
    for r in reps:
        adj[r[base], r[neighbors]] = True
assert np.array_equal(adj,adj.T) and not adj.diagonal().any()
for x in (0,1,417):
    c = adj[:,adj[x]].sum(axis=1)
    assert np.all(c == np.where(e==x,416,np.where(adj[x],100,96)))
assert np.array_equal(adj,adj[outer[:,None],outer])

# The edge stabilizer has two singleton orbits and two 315-orbits.
# Find an actual graph automorphism interchanging the endpoints.
def equivariant(o,u):
    choices = np.asarray(u,dtype=np.int32)
    images = np.zeros((n,len(choices)),dtype=np.int32)
    images[o[0]] = choices
    seen = {int(o[0])}
    todo = [int(o[0])]
    for x in todo:
        for g in J:
            y = int(g[x])
            if y not in seen:
                seen.add(y)
                todo.append(y)
                images[y] = g[images[x]]
    valid = np.ones(len(choices),dtype=bool)
    for g in J:
        keep = np.flatnonzero(valid)
        if not len(keep):
            break
        valid[keep] &= np.all(images[np.ix_(g[o],keep)] ==
                              g[images[np.ix_(o,keep)]],axis=0)
    return [images[o,k] for k in np.flatnonzero(valid)]

opts = []
for o in orbs:
    targets = [u for u in orbs if len(u)==len(o) and
               ((int(u[0]) != int(o[0])) == (len(o) in (1,315)))]
    assert len(targets)==1
    opts.append(equivariant(o,targets[0]))
print("Equivariant choices per orbit:",list(map(len,opts)),flush=True)
edge = None
for choice in product(*opts):
    r = e.copy()
    for o,images in zip(orbs,choice):
        r[o] = images
    if np.array_equal(adj,adj[r[:,None],r]):
        edge = r
        break
assert edge is not None and edge[0]==1
print("Edge-swap reconstruction (orbit root -> image):",
      [(int(o[0]),int(edge[o[0]])) for o in orbs])
ie = np.argsort(edge)
S = np.concatenate([Q, np.array([edge[g[ie]] for g in Q])])
assert len(orbit(S,0)) == n
# Aut(Suzuki graph)=Suz:2. Both perfect subgroups generated by Q
# and Q^edge belong to Suz. Their join is transitive and contains
# the whole point stabilizer G2(4), so is Suz, not its extension.
assert all(np.array_equal(adj,adj[g[:,None],g]) for g in S)
np.savez_compressed("suz_full_action.npz",S=S,outer=outer,adj=adj)

from math import lcm
def cycles(g):
    seen = bytearray(n)
    c = Counter()
    for i in range(n):
        if not seen[i]:
            j = i
            k = 0
            while not seen[j]:
                seen[j] = 1
                j = int(g[j])
                k += 1
            c[k] += 1
    return tuple(sorted(c.items()))

# This is discovery only. Store short reproducible representative words;
# the exact census from turn 3, not sample frequencies, is the target.
rng = np.random.default_rng(1782)
found = {}
for _ in range(2500):
    word = rng.integers(0,len(S),size=22)
    g = e
    for j in word:
        g = S[j][g]
    typ = cycles(g)
    d = lcm(*(k for k,m in typ))
    for k in range(1,d):
        if d%k:
            continue
        if any(k%length==0 for length,m in typ):
            continue
        from math import gcd
        tt = Counter()
        for length,m in typ:
            z = gcd(length,k)
            tt[length//z] += m*z
        key = tuple(sorted(tt.items()))
        if key not in found:
            found[key] = (''.join(map(str,word.tolist())),k)
print("Deranging cycle shapes and (generator word, exponent):")
for key,(word,k) in sorted(found.items(),key=lambda z:(lcm(*(l for l,m in z[0])),z[0])):
    print(key,word,k)
```
