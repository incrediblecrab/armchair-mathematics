```python
import numpy as np
from collections import deque
from fractions import Fraction
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

cols = [
    "3,2,4,28,650,20,440,880,2008100,600,400,800,11000,a6000,84000,8000,10000,a0000,140000,80000,100000,200000,c00000,800000,1008000,2000000",
    "1,1e,c,18,10,1e0,c0,180,100,200,3c00,1001800,3000,2000,4000,78000,30000,60000,40000,780000,300000,600000,400000,800000,1000000,2003000",
    "2,1,4,20,400,8,200,800,8000,40,10,80,10000,80000,20000,100,1000,4000,100000,2000,40000,200000,800000,400000,3000000,2000000",
    "1,10,8,4,2,100,80,40,20,200,2000,1000,800,400,4000,40000,20000,10000,8000,400000,200000,100000,80000,800000,1000000,2000000"
]
mat = [[int(v,16) for v in row.split(",")] for row in cols]

def op(g,v):
    y = 0
    while v:
        t = v & -v
        y ^= g[t.bit_length()-1]
        v ^= t
    return y

def orbit(seed, gens, act):
    items, ids = [seed], {seed: 0}
    maps = [[] for _ in gens]
    for v in items:
        for i,g in enumerate(gens):
            w = act(g,v)
            if w not in ids:
                ids[w] = len(items)
                items.append(w)
            maps[i].append(ids[w])
    return items, np.array(maps, dtype=np.uint16)

pts, pg = orbit(1<<23, mat, op)
lines, gens = orbit((0,1,2), pg, lambda g,L: tuple(sorted(int(g[i]) for i in L)))
d = len(lines)
assert (len(pts),d) == (1755,2925)
stars = [[] for _ in pts]
for j,L in enumerate(lines):
    for p in L:
        stars[p].append(j)
stars = np.array(stars,dtype=np.uint16)
assert stars.shape == (1755,5)
e = np.arange(d,dtype=np.uint16)
def inv(p):
    z = np.empty_like(p)
    z[p] = e
    return z

# All the following generators are words in conjugates of commutators.
# A fixed seed only chooses short generating tuples; no counts are sampled.
pool = []
for i in range(4):
    for j in range(i):
        u,v = gens[i],gens[j]
        c = u[v[inv(u)[inv(v)]]]
        if not np.array_equal(c,e):
            pool.append(c)
            pool.extend(g[c[inv(g)]] for g in gens)
rng = np.random.default_rng(224)
sg = []
for _ in range(6):
    g = e
    for j in rng.integers(len(pool),size=9):
        g = pool[j][g]
    sg.append(g)

T = np.empty((d,d),dtype=np.uint16)
T[0] = e
found = np.zeros(d,dtype=bool)
found[0] = True
orb = [0]
for j in orb:
    for s in sg:
        k = int(s[j])
        if not found[k]:
            found[k] = True
            T[k] = s[T[j]]
            orb.append(k)
assert len(orb) == d
rows = np.arange(d)[:,None]
Ti = np.empty_like(T)
Ti[rows,T] = e

def enumerate_stabilizer(gs):
    entries = [e]
    keys = {e.tobytes()}
    for h in entries:
        for g in gs:
            y = g[h]
            ky = y.tobytes()
            if ky not in keys:
                keys.add(ky)
                entries.append(y)
                assert len(entries) <= 6144
    return entries, keys

hg = []
entries, keys = enumerate_stabilizer(hg)
for j in orb:
    for s in sg:
        h = Ti[s[j]][s[T[j]]]
        if h.tobytes() not in keys:
            hg.append(h)
            entries, keys = enumerate_stabilizer(hg)
assert len(entries) == 6144
G = d * len(entries)
assert G == 17971200
hp = np.array(entries,dtype=np.uint16)
del entries, keys
H = len(hp)
print("Tits line orbit, exact Schreier stabilizer, group order:",d,H,G,flush=True)

# Choose a faithful base for H, giving compact exact identifiers for its elements.
stab = np.arange(H)
B = []
while len(stab) > 1:
    f = np.count_nonzero(hp[stab] == e,axis=0)
    b = int(np.argmin(f))
    assert f[b] < len(stab)
    B.append(b)
    stab = stab[hp[stab,b] == b]
B = np.array(B,dtype=int)
assert len(B) <= 5
def code(y):
    w = np.zeros(y.shape[:-1],dtype=np.uint64)
    for i in range(len(B)):
        w = (w<<12) | y[...,i].astype(np.uint64)
    return w
hk = code(hp[:,B])
sort = np.argsort(hk)
hk, hp = hk[sort],hp[sort]
assert np.all(hk[1:] > hk[:-1])
def hid(y):
    w = code(y)
    j = np.searchsorted(hk,w)
    assert np.all(j < H) and np.array_equal(hk[j],w)
    return j
hi = np.empty_like(hp)
hi[np.arange(H)[:,None],hp] = e
invh = hid(hi[:,B])
del hi
identity = int(hid(e[B]))
print("H base (zero-based line indices):",B.tolist(),flush=True)

anchors, tables, masses, rep_h, rep_f = [], [], [], [], []
owner = np.full(d,-1,dtype=np.int32)
tr = np.zeros(d,dtype=np.int32)
offset = 0
for f in range(d):
    if owner[f] >= 0:
        continue
    orbitf, first = np.unique(hp[:,f],return_index=True)
    owner[orbitf] = len(anchors)
    tr[orbitf] = first
    anchors.append(f)
    K = np.flatnonzero(hp[:,f] == f)
    assert len(orbitf)*len(K) == H
    kgen, left = [], []
    closed = {identity}
    for k in K:
        if int(k) in closed:
            continue
        kgen.append(k)
        left.append(hid(hp[k][hp[:,B]]))
        todo = deque(closed)
        while todo:
            i = todo.popleft()
            for step in left:
                w = int(step[i])
                if w not in closed:
                    closed.add(w)
                    todo.append(w)
    assert len(closed) == len(K)
    moves = []
    for k in kgen:
        khat = Ti[f][hp[k][T[f]]]
        moves.append(hid(khat[hp[:,hp[invh[k],B]]]))
    if moves:
        a = np.tile(np.arange(H),len(moves))
        b = np.concatenate(moves)
        graph = coo_matrix((np.ones(len(a),dtype=bool),(a,b)),shape=(H,H)).tocsr()
        cnt, lbl = connected_components(graph,directed=False)
    else:
        cnt,lbl = H,np.arange(H)
    _,first = np.unique(lbl,return_index=True)
    tables.append(offset+lbl)
    masses.extend((len(orbitf)*np.bincount(lbl)).tolist())
    rep_h.extend(first.tolist())
    rep_f.extend([f]*cnt)
    offset += cnt
    print("line suborbit, H-classes:",len(orbitf),cnt,flush=True)

mass = np.array(masses)
tables = np.array(tables)
af = np.array(anchors)[owner]
assert int(mass.sum()) == G

def hclasses(act):
    f = act(np.zeros((1,1),dtype=np.uint16))[:,0]
    h = tr[f]
    v = hp[h[:,None],B]
    y = hp[invh[h,None],act(v)]
    p = Ti[af[f,None],y]
    return tables[owner[f],hid(p)]

gclass = np.full(len(mass),-1,dtype=int)
records, products = [], []
for i,(anchor,hi) in enumerate(zip(rep_f,rep_h)):
    if gclass[i] >= 0:
        continue
    x = T[anchor][hp[hi]]
    def conj(v):
        return Ti[rows,x[T[rows,v]]]
    ids, mult = np.unique(hclasses(conj),return_counts=True)
    assert i in ids and np.all(gclass[ids] == -1)
    gclass[ids] = len(records)
    size = int(mass[ids].sum())
    assert H % int(mass[i]) == 0
    c = H//int(mass[i])*int(mult[ids == i][0])
    assert size*c == G
    fix = int(np.count_nonzero(x == e))
    pfix = int(np.count_nonzero(np.all(np.sort(x[stars],axis=1)==stars,axis=1)))
    order,y = 1,x
    while not np.array_equal(y,e):
        y = x[y]
        order += 1
        assert order <= 32
    records.append((order,c,size,fix,pfix,anchor,int(hk[hi])))
    products.append(np.unique(hclasses(lambda v: x[conj(v)])))

assert np.all(gclass >= 0)
assert sum(G//r[1] for r in records) == G
for j in (3,4):
    assert sum(r[2]*r[j] for r in records) == G
transitions = [set(map(int,gclass[a])) for a in products]
for j,r in enumerate(records):
    if r[0] == 1:
        continue
    seen,todo = {j},[j]
    for k in todo:
        for v in transitions[k]-seen:
            seen.add(v)
            todo.append(v)
    assert sum(records[k][2] for k in seen) > G//2
print("Computational simplicity verified; class-size sum:",sum(r[2] for r in records))
print("ID order centralizer class-size fixed-lines fixed-points transversal-line H-base-code")
for i,r in enumerate(records,1):
    print(i,*r)
for j,degree in ((3,2925),(4,1755)):
    zeros = [(i,r[0],r[1]) for i,r in enumerate(records,1) if r[j]==0]
    D = sum(G//c for _,_,c in zeros)
    print("degree",degree,"zero (local ID,order,centralizer)",zeros,
          "D",D,"delta",Fraction(D,G),"325D-89|G|",325*D-89*G)
    if degree==2925:
        assert 325*D == 89*G
```
