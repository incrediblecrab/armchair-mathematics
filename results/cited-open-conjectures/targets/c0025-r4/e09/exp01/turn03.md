```python
from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np

# Use the triality actions from turn 2, or rebuild them if runs are isolated.
artifact = Path("triality-mfxw8ybo/actions.npz")
if artifact.is_file():
    with np.load(artifact, allow_pickle=False) as data:
        P, L = data["plane"], data["line"]
else:
    M = np.zeros((8, 8), dtype=np.uint8)
    for x in range(8):
        for y in range(8):
            a, b = x, y
            while b:
                if b & 1:
                    M[x, y] ^= a
                a <<= 1
                if a & 8:
                    a ^= 11
                b >>= 1
    I = np.eye(8, dtype=np.uint8)
    def mm(a, b):
        return np.bitwise_xor.reduce(M[a[:, :, None], b[None, :, :]], axis=1)
    def root(i, t, neg=False):
        a = I.copy()
        pairs = (((0,1),(5,4)), ((1,2),(6,5)), ((2,3),(7,6)), ((2,7),(3,6)))
        for j,k in pairs[i]:
            if neg:
                j,k = k,j
            a[j,k] = t
        return a
    def short(t, neg=False):
        u = M[t,t]
        return mm(mm(root(0,t,neg),root(2,u,neg)),root(3,M[u,u],neg))
    def weyl(t):
        return mm(mm(short(t),short(int(np.flatnonzero(M[t]==1)[0]),True)),short(t))
    gens = ([short(t) for t in (1,2,4)] + [short(t,True) for t in (1,2,4)]
            + [root(1,1),root(1,1,True),mm(weyl(2),weyl(1))])
    def canon(a):
        a = a.copy()
        for i in range(len(a)):
            j,k = min((int(np.flatnonzero(a[k])[0]),k) for k in range(i,len(a)))
            a[[i,k]] = a[[k,i]]
            a[i] = M[int(np.flatnonzero(M[a[i,j]]==1)[0]),a[i]]
            for k in range(len(a)):
                if k != i:
                    a[k] ^= M[a[k,j],a[i]]
        return a
    def orbit(d):
        pts = [I[:d].copy()]
        ix = {pts[0].tobytes():0}
        rows = []
        for v in pts:
            row = []
            for g in gens:
                w = canon(mm(v,g.T))
                key = w.tobytes()
                if key not in ix:
                    ix[key] = len(pts)
                    pts.append(w)
                row.append(ix[key])
            rows.append(row)
        return np.asarray(rows,dtype=np.uint16).T.copy()
    P,L = orbit(2),orbit(1)

N = 211341312
assert P.shape == (9,819) and L.shape == (9,2457)
hg = [0,1,2,6,7,8]
assert np.all(L[hg,0] == 0)
rng = np.random.default_rng(312819)
ip, il = (np.arange(n,dtype=np.uint16) for n in (819,2457))

# T is a left transversal for H, the stabilizer of line point 0.
tp, tl = [ip], [il]
images = [0]
seen = {0}
for i,x in enumerate(images):
    for j,y in enumerate(L[:,x]):
        y = int(y)
        if y not in seen:
            seen.add(y)
            images.append(y)
            tp.append(P[j,tp[i]])
            tl.append(L[j,tl[i]])
T, TL = np.asarray(tp), np.asarray(tl)
del tp, tl
assert len(T) == 2457
TI = np.empty_like(T)
TI[np.arange(len(T))[:,None], T] = ip

# Enumerate H by short words; 86016 distinct tuple images attain its order bound.
nh = N//len(T)
parents, labels = [-1], [-1]
a = rng.choice(819,8,replace=False).astype(np.uint16)[None,:]
seen = {a.tobytes()}
levels = []
start = 0
while len(seen) < nh:
    nextrows = []
    end = len(parents)
    for j in hg:
        b = P[j,a]
        take = []
        for i,v in enumerate(b):
            key = v.tobytes()
            if key not in seen:
                seen.add(key)
                parents.append(start+i)
                labels.append(j)
                take.append(i)
        if take:
            nextrows.append(b[take])
    assert nextrows and len(seen) <= nh
    levels.append((end,len(parents)))
    start = end
    a = np.concatenate(nextrows)
assert len(parents) == nh == 86016
del seen, a
parents, labels = np.asarray(parents), np.asarray(labels)
H = np.empty((nh,819),dtype=np.uint16)
H[0] = ip
for lo,hi in levels:
    for k in range(lo,hi,512):
        sl = slice(k,min(k+512,hi))
        H[sl] = P[labels[sl,None],H[parents[sl]]]
def lift_h(i):
    word = []
    while i:
        word.append(labels[i])
        i = parents[i]
    g = il
    for j in reversed(word):
        g = L[j,g]
    return g

# A base makes comparing six point images an exact equality test in G.
weights = np.uint64(1024)**np.arange(6,dtype=np.uint64)
def pack(x):
    return x.astype(np.uint64) @ weights
for _ in range(100):
    B = rng.choice(819,6,replace=False)
    hb = np.sort(pack(H[:,B]))
    tb = pack(TI[:,B])
    if len(np.unique(hb)) == nh and np.isin(tb,hb).sum() == 1:
        break
else:
    raise ArithmeticError("no certified base")
hib = np.column_stack([np.argmax(H==b,axis=1) for b in B])
print("3D4(2) certified base (degree 819, zero-based):", B.tolist(),flush=True)

def signature(g):
    seen = bytearray(len(g))
    c = Counter()
    for i in range(len(g)):
        if not seen[i]:
            j = i
            k = 0
            while not seen[j]:
                seen[j] = 1
                k += 1
                j = int(g[j])
            c[k] += 1
    return tuple(sorted(c.items()))
def power(g,k):
    r = np.arange(len(g),dtype=np.uint16)
    while k:
        if k&1:
            r = g[r]
        g = g[g]
        k >>= 1
    return r
def matches(orb, keys):
    idx = np.searchsorted(orb,keys)
    return int(np.count_nonzero(orb[np.minimum(idx,len(orb)-1)]==keys))

arh, art = np.arange(nh)[:,None], np.arange(len(T))[:,None]
rows, bysig = [], {}
covered = 0
def add(g,l):
    global covered
    sig = signature(g)
    ts = pack(TI[art,g[T[:,B]]])
    for orb in bysig.get(sig,()):
        if matches(orb,ts):
            return
    orb = np.unique(pack(H[arh,g[hib]]))
    assert nh % len(orb) == 0
    # Each successful t gives |C_H(g)| centralizing elements in the coset tH.
    c = (nh//len(orb))*matches(orb,ts)
    assert c and N%c == 0
    s = N//c
    o = lcm(*(k for k,m in sig))
    assert np.array_equal(power(l,o),il)
    rows.append((o,dict(sig).get(1,0),int(np.count_nonzero(l==il)),s))
    bysig.setdefault(sig,[]).append(orb)
    covered += s
    assert covered <= N
    for p in (2,3,7,13):
        if o%p == 0:
            add(power(g,o//p),power(l,o//p))

add(ip,il)
for g,l in zip(P,L):
    add(g,l)
for i in range(1,10001):
    if covered == N:
        break
    t,h = int(rng.integers(len(T))),int(rng.integers(nh))
    add(T[t,H[h]],TL[t,lift_h(h)])
print("classes (order, fix819, fix2457, size):",sorted(rows))
print("class sum / order:",covered,N,flush=True)
assert covered == N
for col,n,expected in [(1,819,92221440),(2,2457,120922112)]:
    assert sum(r[col]*r[3] for r in rows) == N
    miss = sorted((r[0],r[3]) for r in rows if not r[col])
    d = sum(s for _,s in miss)
    assert d == expected
    print("degree",n,"missed (order,size)",miss,"D",d,
          "delta",Fraction(d,N),"margin",325*d-89*N)
```
