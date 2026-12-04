```python
import itertools as it
import math
from collections import Counter
import numpy as np

g = (1, 2, 4, 8, 16, 31)
P = [g[i] ^ g[j] for i, j in it.combinations(range(6), 2)]
T = [g[i] ^ g[j] ^ g[k] for i, j, k in it.combinations(range(5), 3)]
assert sorted([*g, *P, *T]) == list(range(1, 32))
perms = list(it.permutations(g))
pimages = [[P.index(h[i] ^ h[j]) for i, j in it.combinations(range(6), 2)] for h in perms]
timages = [[T.index(h[i] ^ h[j] ^ h[k]) for i, j, k in it.combinations(range(5), 3)] for h in perms]

def masktable(rows, dtype):
    a = np.asarray(rows, dtype=dtype)
    n, k = a.shape
    table = np.zeros((n, 1 << k), dtype=dtype)
    for j in range(k):
        q = 1 << j
        table[:, q:2*q] = table[:, :q] | (np.array(1, dtype=dtype) << a[:, j:j+1])
    return table

lo = masktable([r[:8] for r in pimages], np.uint16)
hi = masktable([r[8:] for r in pimages], np.uint16)
tm = masktable(timages, np.uint16)
pb = masktable([P], np.uint32)[0]
tb = masktable([T], np.uint32)[0]
s0 = sum(1 << x for x in g)
seen = np.zeros(32768, bool)
blocks = []
mass = 0
for b in range(32768):
    if seen[b]:
        continue
    orbit = lo[:, b & 255] | hi[:, b >> 8]
    seen[orbit] = True
    stabilizer = orbit == b
    canon = tm[stabilizer].min(axis=0)
    reps = np.flatnonzero(canon == np.arange(1024))
    blocks.append(np.uint32(s0) | pb[b] | tb[reps])
    mass += (720 // int(stabilizer.sum())) * sum(np.bincount(canon, minlength=1024)[reps]).item()
S = np.concatenate(blocks)
assert len(blocks) == 156 and mass == 2**25
print("S0 supersets: S6-orbits, labeled mass:", len(S), mass, flush=True)

# Every distinct triple is a translate of {0,a,b}; in its four-point
# plane all four possible triples are translates of one another.
planes = [(a,b) for a in range(1,32) for b in range(a+1,32) if b < (a^b)]
assert len(planes) == 155
all32 = 2**32-1
low = [np.uint32(sum(1 << x for x in range(32) if not x & (1 << j))) for j in range(5)]
def undominated(ss):
    B = [ss | np.uint32(1)]
    for j in range(5):
        d = np.uint32(1 << j)
        B += [((m & low[j]) << d) | ((m >> d) & low[j]) for m in B]
    keep = np.ones(len(ss), bool)
    for a,b in planes:
        keep &= (B[0] | B[a] | B[b]) != np.uint32(all32)
    return keep

U = S[undominated(S)]
def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m ^= v

def graph(m):
    steps = list(bits(m | 1))
    return steps, [sum(1 << (x ^ t) for t in steps) for x in range(32)]

def paths(B, count=False):
    first = []
    def visit(path, allowed):
        last = path[-1]
        cand = allowed & B[last] & ~(1 << last)
        if len(path) == 5:
            if cand and not first:
                first.extend((*path, next(bits(cand))))
            return cand.bit_count()
        total = 0
        for y in bits(cand):
            total += visit((*path,y), allowed & ~B[last])
            if total and not count:
                break
        return total
    rooted = visit((0,), all32)
    return rooted*16 if count else bool(rooted), first

V = []
for m in map(int,U):
    if not paths(graph(m)[1])[0]:
        V.append(m)
print("degree : (orbits, no dominating triple, also P6-free)")
h = [Counter(int(m).bit_count() for m in seq) for seq in (S,U,V)]
print({d: tuple(c[d] for c in h) for d in sorted(h[0])})
print("total no dominating triple, also P6-free:", len(U), len(V), flush=True)

X = np.arange(32)
trip = tuple(np.array(list(it.combinations_with_replacement(range(32),3))).T)
def game(m):
    steps, B = graph(m)
    safe = np.array([not ((B[0] >> x) & 1) for x in X.tolist()])
    W = safe[:,None,None] & safe[None,:,None] & safe[None,None,:]
    trail = [int(W[trip].sum())]
    idx = [X ^ t for t in steps]
    while W.any():
        reply = W.copy()
        for p in idx[1:]:
            reply |= W[np.ix_(p,p,p)]
        for axis in range(3):
            new = reply.copy()
            for p in idx[1:]:
                new &= np.take(reply,p,axis=axis)
            reply = new
        new = W & reply
        if np.array_equal(new,W):
            break
        W = new
        trail.append(int(W[trip].sum()))
    covered = np.zeros_like(W)
    if W.any():
        for r in X:
            p = X ^ r
            covered |= W[np.ix_(p,p,p)]
    return trail, int(covered[trip].sum())

print("S0: (induced P6 vertex sets, witness); (3-cop fixed-point trail, covered openings):",
      paths(graph(s0)[1],True), game(s0), flush=True)
trails = Counter()
for m in V:
    trail, cov = game(m)
    trails[len(trail)-1,trail[-1],cov] += 1
    if cov == math.comb(34,3):
        print("HIT:", list(bits(m)), paths(graph(m)[1],True), trail, cov, flush=True)
print("S0 survivor games: (strict rounds, fixed states, covered openings):", dict(trails))
```
