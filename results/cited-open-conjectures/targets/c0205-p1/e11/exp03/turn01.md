```python
from itertools import permutations, combinations
from functools import lru_cache
import numpy as np

A = (1, 5, 7, 9, 11, 13)
B = (2, 4, 6, 8, 10, 14)
V = A + B
seed = (0,2564,16530,0,16932,8576,3360,8288,9792,18434,450,530,0,1184,10260,0)
rows = list(seed)
for u, old, new in [(2,1,8), (5,8,1), (6,5,2), (1,2,5)]:
    assert rows[u] & (1 << old) and not rows[u] & (1 << new)
    rows[u] ^= (1 << old) | (1 << new)

n = len(V)
full = (1 << n) - 1
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def labels(m):
    return tuple(sorted(V[i] for i in bits(m)))

R = [sum(1 << V.index(v) for v in bits(rows[u])) for u in V]
dout = [r.bit_count() for r in R]
din = [sum((r >> j) & 1 for r in R) for j in range(n)]
assert list(zip(dout, din)) == [(3,4)]*6 + [(4,3)]*6
H = [(i,j) for i in range(n) for j in bits(R[i]) if dout[i] > 3 and din[j] > 3]
assert len(H) == 10 and sum(dout) == 42

def loopless_perms(offset):
    return [p for p in permutations(range(6))
            if all(not (R[offset+p[j]] & (1 << (offset+j))) for j in range(6))]

P, Q = loopless_perms(0), loopless_perms(6)
def image_table(perms):
    return np.array([[sum(1 << p[j] for j in bits(m)) for m in range(64)]
                     for p in perms], dtype=np.uint8)

tables = (image_table(P), image_table(Q))
@lru_cache(None)
def compatible(side, x, y):
    return np.flatnonzero((tables[side][:, y] & x) == 0)

bad = np.zeros((len(P),len(Q)), dtype=bool)
hit = np.zeros((len(H),len(P),len(Q)), dtype=bool)
def mark(dest, x, y):
    a = compatible(0, x & 63, y & 63)
    b = compatible(1, x >> 6, y >> 6)
    if a.size and b.size:
        dest[np.ix_(a,b)] = True

@lru_cache(None)
def subsets(m, size):
    return tuple(sum(1 << j for j in t) for t in combinations(bits(m), size))

# For each X, build every zero rectangle and every heavy sole-1 rectangle.
# A rectangle becomes a cut precisely when X and the renamed Y are disjoint.
nz = 0
nh = [0]*len(H)
for x in range(1, full+1):
    ysize = 10 - x.bit_count()
    if not 1 <= ysize <= 9:
        continue
    used = repeated = 0
    for i in bits(x):
        repeated |= used & R[i]
        used |= R[i]
    z = full ^ used
    for y in subsets(z, ysize):
        nz += 1
        mark(bad, x, y)
    for h,(i,j) in enumerate(H):
        if (x >> i) & 1 and not (repeated >> j) & 1:
            for y0 in subsets(z, ysize-1):
                nh[h] += 1
                mark(hit[h], x, y0 | (1 << j))

good = ~bad
score = hit.sum(axis=0)
print("assignments 518400; loopless factors/product:", len(P), len(Q), bad.size)
print("zero rectangles:", nz, "heavy sole-1 rectangles:", sum(nh))
print("strong:", int(good.sum()), "not strong:", int(bad.sum()))
assert good.any()
hist = np.bincount(score[good], minlength=11)
print("jointly critical heavy arcs -> assignments:", dict(enumerate(hist.tolist())))
print("original heavy entries (before permutation) -> strong assignments witnessing them:",
      [((V[i],V[j]),int((hit[h] & good).sum())) for h,(i,j) in enumerate(H)])
identity = tuple(range(6))
ii, jj = P.index(identity), Q.index(identity)
print("repaired identity strong/critical-heavy:", bool(good[ii,jj]),
      int(score[ii,jj]) if good[ii,jj] else None)

best = int(score[good].max())
a,b = map(int, np.argwhere(good & (score == best))[0])
pi = P[a] + tuple(6+j for j in Q[b])
D = [sum(1 << pi[j] for j in bits(r)) for r in R]
print("maximizer: images of A and B in supplied order:",
      tuple(V[j] for j in pi[:6]), tuple(V[j] for j in pi[6:]))
print("outgoing masks, original 16 slots:",
      tuple(sum(1 << V[j] for j in bits(D[V.index(u)])) if u in V else 0 for u in range(16)))

# Independent check of the maximizer from the definition, including each D-e.
deletions = [sum(1 << j for j in t) for k in range(3) for t in combinations(range(n),k)]
assert len(deletions) == 79
def reach(G, root, live):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        new = G[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def failures(G):
    rev = [sum(1 << u for u in range(n) if (G[u] >> v) & 1) for v in range(n)]
    failed = []
    for s in deletions:
        live = full ^ s
        root = (live & -live).bit_length()-1
        if reach(G,root,live) != live or reach(rev,root,live) != live:
            failed.append(s)
    return failed

assert not failures(D)
print("maximizer strong deletion checks: 79/79")
actual_heavy = {(i,pi[j]):h for h,(i,j) in enumerate(H)}
witnesses, removable = [], []
ncrit = 0
for u,r in enumerate(D):
    for v in bits(r):
        G = D.copy()
        G[u] ^= 1 << v
        f = failures(G)
        ncrit += bool(f)
        if (u,v) not in actual_heavy:
            assert f
            continue
        assert bool(f) == bool(hit[actual_heavy[u,v],a,b])
        if f:
            s = f[0]
            x = reach(G,u,full ^ s)
            y = full ^ (x | s)
            assert (y >> v) & 1
            assert [(i,j) for i in bits(x) for j in bits(D[i] & y)] == [(u,v)]
            witnesses.append(((V[u],V[v]), labels(s), labels(x), labels(y)))
        else:
            removable.append((V[u],V[v]))
assert ncrit == 32 + best
print("critical arcs:", ncrit, "/ 42")
print("critical heavy certificates (arc,S,X,Y):", witnesses)
print("removable arcs (D-e passes 79/79 each):", removable)
```
