```python
from itertools import permutations, combinations
from collections import Counter, defaultdict
from functools import lru_cache
import hashlib
import numpy as np

# Plant an EXACT solution of the end-marker odd-parent test into the seed,
# rather than hoping that independent random packs solve it.
rng = np.random.Generator(np.random.PCG64(367003))
W = list(permutations(range(1, 8)))
wid = {w:k for k,w in enumerate(W)}
N = len(W)
T = list(combinations(range(7), 2))
def sw(w,a,b):
    v = list(w)
    v[a],v[b] = v[b],v[a]
    return tuple(v)
def move(w,i):
    return w[:i] + w[i+1:] + w[i:i+1]
S = np.array([[wid[sw(w,*s)] for w in W] for s in T])
M = np.array([[wid[move(w,i)] for w in W] for i in range(7)])
bad = np.zeros((N,N), bool)
for m in S:
    bad[np.arange(N),m] = True
    bad[np.arange(N),S[:,m]] = True
assert np.all(bad.sum(axis=1)==197)
rank = np.array([w.index(1) for w in W])
pools = [np.flatnonzero(rank==i) for i in range(7)]
used = np.zeros(N,bool)
packs, surplus = [], []
def add(P):
    P = np.asarray(P,dtype=int)
    assert len(set(P))==8 and not used[P].any()
    assert not np.triu(bad[P[:,None],P],1).any()
    h = np.bincount(rank[P],minlength=7)
    assert sorted(h)==[1]*6+[2]
    used[P] = True
    packs.append(P.copy())
    surplus.append(int(h.argmax()))
    return len(packs)-1

def fresh(extra,trans,k):
    orbit_used = used.copy()
    P = []
    for h in list(range(7))+[extra]:
        for x in rng.permutation(pools[h]):
            if P and bad[x,P].any():
                continue
            orb = [x]
            for _ in range(k-1):
                orb.append(trans[orb[-1]])
            if not orbit_used[orb].any():
                P.append(x)
                orbit_used[orb] = True
                break
        else:
            raise RuntimeError(("no unused orbit",h,k))
    return np.array(P)

root = fresh(0,M[6],1)
add(root)
for s in S:
    add(s[root])
# The first 22 packs give the root and its 21 small-swap preimages.
# For each nontrivial move-to-end, plant 29 preimages whose images
# are also packs. This covers the 29 possible partners of that star.
def needed_rank(i):
    # When token 8 is exchanged with star i, prescribe the same cyclic
    # phase as the root at q=7, ensuring the exchanged Young counts.
    p = (i+1)%8
    return p-int(p>i)
assigned = {}
for i in range(6):
    k = 7-i
    orbit_pairs = []
    while len(orbit_pairs)<29:
        extra = (move(tuple(range(7)),i)[needed_rank(i)] if not orbit_pairs
                 else int(np.argmin(np.bincount(surplus,minlength=7))))
        P = fresh(extra,M[i],k)
        ids = []
        for _ in range(k):
            ids.append(add(P))
            P = M[i,P]
        orbit_pairs.extend(zip(ids,ids[1:]+ids[:1]))
    for b,(source,target) in enumerate(orbit_pairs[:29],7):
        assigned[i,b] = source,target
    assert surplus[assigned[i,7][1]]==needed_rank(i)

# Complete the partition, preserving the "one of every rank of label 1
# plus one surplus" property. Repair conflicts by exchanges of equal rank.
left = np.flatnonzero(~used)
n = len(left)//8
extra = np.bincount(rank[left],minlength=7)-n
assert min(extra)>=0 and sum(extra)==n
ranks = np.column_stack((np.tile(np.arange(7),(n,1)),
                         np.repeat(np.arange(7),extra)))
G = np.empty((n,8),int)
for h in range(7):
    G[ranks==h] = rng.permutation(left[rank[left]==h])
for it in range(5000):
    dirty = np.argwhere(np.triu(bad[G[:,:,None],G[:,None,:]],1))
    if not len(dirty):
        break
    g,j,_ = dirty[int(rng.integers(len(dirty)))]
    v = G[g,j]
    for ij in rng.permutation(np.flatnonzero(ranks==ranks[g,j])):
        f,k = divmod(int(ij),8)
        if f==g:
            continue
        u = G[f,k]
        if (not bad[u,np.delete(G[g],j)].any()
            and not bad[v,np.delete(G[f],k)].any()):
            G[f,k],G[g,j] = v,u
            break
    else:
        raise RuntimeError("no repairing exchange")
assert not np.triu(bad[G[:,:,None],G[:,None,:]],1).any()
for P in G:
    add(P)
C = np.empty(N,int)
C[np.array(packs).ravel()] = np.repeat(np.arange(630),8)
assert used.all() and Counter(surplus)=={i:90 for i in range(7)}
print("seed SHA256 (ordered lex S7 indices, uint16 LE), repair exchanges:",
      hashlib.sha256(np.array(packs,dtype="<u2").tobytes()).hexdigest(),it,flush=True)

edges = list(combinations(range(36),2))
eid = {e:i for i,e in enumerate(edges)}
def decode(v):
    return tuple(x for x in v if x<=34)
def key(w):
    a = tuple(x for x in w if x<=8)
    return tuple(x if x>8 else 0 for x in w),a.index(8)
def physical(v):
    return eid[tuple(i for i,x in enumerate(v) if x>=35)]
odd = tuple(range(1,35))+(36,35)
info = {}
for s in edges:
    v = sw(odd,*s)
    info[s] = (*key(decode(v)),physical(v))

# Fill all 609 external contributions, checking that the prescribed entries
# are compatible with actual bijections, not just an unconstrained cover.
other = [s for s in edges if s[0]>=7 and s!=(34,35)]
sp = np.array(surplus)
for attempt in range(100):
    D = dict(assigned)
    avail = set(range(22,630))-{a for a,b in D.values()}
    a = min(x for x in avail if sp[x]==needed_rank(6))
    D[6,7] = a,a
    avail.remove(a)
    for s,x in zip([(6,i) for i in range(8,36)]+other,
                   rng.permutation(sorted(avail)),strict=True):
        D[s] = int(x),int(x)
    D[34,35] = 0,0
    assert sorted(a for a,b in D.values())==[0]+list(range(22,630))
    phases = defaultdict(dict)
    pins = defaultdict(dict)
    rev = defaultdict(dict)
    consistent = True
    for s in edges:
        c = 0 if s in T else D[s][1]
        H,q,slot = info[s]
        r = surplus[c]
        h = (r+int(r>=q)-q)%8
        assert h
        if (phases[H].setdefault(slot,h)!=h or
            pins[H,q].setdefault(c,slot)!=slot or
            rev[H,q].setdefault(slot,c)!=c):
            consistent = False
            break
    if consistent and all(max(Counter(d.values()).values())<=90 for d in phases.values()):
        break
else:
    raise RuntimeError("inconsistent local transport prescriptions")
print("pinned eight-star skeletons, (skeleton,q,color) entries:",
      len(phases),sum(map(len,pins.values())),flush=True)

# Deterministically extend to global transports. Each slot has a phase
# h=1,...,7. At eight-star position q of token 8 its surplus position of
# label 1 is (q+h)%8. Thus each fixed position of 1 gets 7 baseline
# occurrences plus one surplus, exactly 8, just as when 8 is fixed.
@lru_cache(None)
def phasevec(H):
    v = np.zeros(630,dtype=int)
    for slot,h in phases.get(H,{}).items():
        v[slot] = h
    v[v==0] = np.repeat(np.arange(1,8),90-np.bincount(v,minlength=8)[1:])
    return v
@lru_cache(None)
def table(H,q):
    ph = phasevec(H)
    z = np.full(630,-1,dtype=int)
    for c,slot in pins.get((H,q),{}).items():
        z[c] = slot
    occupied = np.zeros(630,bool)
    occupied[z[z>=0]] = True
    ch = (sp+(sp>=q)-q)%8
    for h in range(1,8):
        z[(z<0)&(ch==h)] = np.flatnonzero((~occupied)&(ph==h))
    assert np.array_equal(np.sort(z),np.arange(630)) and np.array_equal(ph[z],ch)
    return z
for H in list(phases)+[None]:
    for q in range(8):
        tab = table(H,q)
        inv = np.argsort(tab)
        if q==0:
            bal = np.zeros((8,630),dtype=int)
        for p in range(8):
            if p!=q:
                bal[p] += 1+(sp[inv]==p-int(p>q)).astype(int)
    assert (bal==8).all()
def lookup(H,q):
    return table(H if H in phases else None,q)
def slot(w):
    H,q = key(w)
    return int(lookup(H,q)[C[wid[tuple(x for x in w if x<=7)]]])

# Evaluate all 5040*630 neighbor selections. Parity is automatic for
# neighbors of odd parents; skeletons, unordered marker positions and
# the induced small-word reordering are independent of marker order.
cover = np.zeros(N,int)
for s in edges:
    H,q,p = info[s]
    order = S[T.index(s)] if s in T else M[s[0]] if s[0]<7 else np.arange(N)
    hits = lookup(H,q)[C[order]]==p
    assert hits.sum()==8
    cover += hits
print("exact root odd-parent coverage multiplicities:",sorted(Counter(cover).items()))
assert (cover==1).all()
def parity(v):
    return sum(a>b for a,b in combinations(v,2))%2
def center(w):
    a,b = edges[slot(w)]
    v = list(w)
    v.insert(a,35)
    v.insert(b,36)
    v = tuple(v)
    return sw(v,a,b) if parity(v) else v
for w in (W[0],W[1701],W[-1]):
    v = w+tuple(range(8,37))
    if not parity(v):
        v = sw(v,34,35)
    assert sum(center(decode(f))==f for s in edges for f in [sw(v,*s)])==1

# Test the completed transports outside the planted parents. Print an
# actual failure of uniqueness, not just a failed necessary condition.
def find():
    e = center(tuple(range(1,35)))
    for s in edges[:70]:
        o = sw(e,*s)
        for t in edges:
            if t==s:
                continue
            f = sw(o,*t)
            if slot(decode(f))==physical(f):
                assert f==center(decode(f)) and e!=f and sw(f,*t)==o
                return e,f,tuple(i+1 for i in s),tuple(i+1 for i in t)
print("completed tables: explicit e,f,s,t with s e=t f:",find(),flush=True)
```
