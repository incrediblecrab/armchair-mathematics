```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random
import numpy as np

def mask(xs):
    return sum(1 << x for x in xs)

def transpose(rows):
    return tuple(mask(i for i, r in enumerate(rows) if r >> j & 1)
                 for j in range(len(rows)))

def halves(n):
    return list(product(*[
        [mask(c) for c in combinations([j for j in range(n) if j != i], 3-(i < 3))]
        for i in range(n)]))

def ports(n):
    return [mask(c) for c in combinations(range(n), 3)]

@lru_cache(None)
def fillings(r, c):
    if not r:
        return ((),) if not any(c) else ()
    ans = []
    for J in combinations([j for j, x in enumerate(c) if x > 0], r[0]):
        m = mask(J)
        cc = tuple(x - ((m >> j) & 1) for j, x in enumerate(c))
        if max(cc) <= len(r)-1:
            ans.extend((m,)+t for t in fillings(r[1:], cc))
    return tuple(ans)

# l gives A->A rows, g gives the TRANSPOSE of B->B rows.
# Internal A_i->B_i, i=0,1,2. The three external contacts on
# either side are at distinct vertices. Internal B->A margins
# are forced by the nine-heavy-arc budget, not sampled degrees.
def complete(l, I, g, o):
    n = len(l)
    b = transpose(g)
    c = tuple(4-z.bit_count()-((I >> i)&1) for i,z in enumerate(transpose(l)))
    r = tuple(4-z.bit_count()-((o >> i)&1) for i,z in enumerate(b))
    if min(r+c) < 0:
        return ()
    assert sum(c) == sum(r) == n
    top = tuple(z | ((1 << (n+i)) if i < 3 else 0) for i,z in enumerate(l))
    return [(top + tuple((z << n) | f for z,f in zip(b,F)), o << n, I)
            for F in fillings(r,c)]

def relabel(rows, m, p):
    def perm(z):
        return mask(p[i] for i in range(len(p)) if z >> i & 1)
    out = [0]*len(p)
    for i, r in enumerate(rows):
        out[p[i]] = perm(r)
    return tuple(out), perm(m)

L4, L5 = halves(4), halves(5)
# With NO far deletion, test the actual one-way backbone: each far
# entry reaches some matching tails, and each exit is reached from
# some matching heads. Intersecting index sets give an actual path.
def match_indices(rows, u):
    seen = 1 << u
    while True:
        t = seen
        for i, r in enumerate(rows):
            if seen >> i & 1:
                t |= r
        if t == seen:
            return seen & 7
        seen = t

reachable = Counter(match_indices(g,u) for g in L5 for u in range(5))
print("far half, intact: matching-index masks and counts", sorted(reachable.items()),
      "disjoint pairs of possible masks",
      sum(1 for x in reachable for y in reachable if not x & y), flush=True)
assert all(x & y for x in reachable for y in reachable)

# Exhaust all labeled order-8 sides with normalized A->B matching.
# Reduce only the base by simultaneous permutations of matching indices;
# all B->A realizations are visited and base-orbit sizes restore counts.
states = [(l,p) for l in L4 for p in ports(4)]
idx = {x:i for i,x in enumerate(states)}
actions = [[idx[relabel(l,m,p+(3,))] for l,m in states]
           for p in permutations(range(3))]
small, weights = [], []
for i,(l,I) in enumerate(states):
    for j,(g,o) in enumerate(states):
        orb = {(p[i],p[j]) for p in actions}
        if (i,j) != min(orb):
            continue
        ds = complete(l,I,g,o)
        small.extend(ds)
        weights.extend([len(orb)] * len(ds))

# An optimistic but rigorous small-side screen. For |T|=2 the far
# side is intact and all entries reach all exits, as checked above.
# For |T|<2 grant the witness even if ALL far routes would survive.
# Hence a failed arc cannot be rescued by any far side or bijection.
parts = [(u,t,255^u^t) for u in range(1,255) for t in range(256)
         if not u&t and t.bit_count() <= 2 and (u|t) != 255]
U,T,W = np.array(parts, dtype=np.uint16).T
two = np.array([int(t).bit_count()==2 for t in T])
hist = Counter()
banks = defaultdict(list)
rng = Random(261014979)
for start in range(0,len(small),64):
    batch = small[start:start+64]
    R = np.asarray([d[0] for d in batch], dtype=np.uint16)
    O = np.asarray([d[1] for d in batch], dtype=np.uint16)[:,None]
    I = np.asarray([d[2] for d in batch], dtype=np.uint16)[:,None]
    union = np.zeros((len(batch),256), dtype=np.uint16)
    dup = np.zeros_like(union)
    for i in range(8):
        k = 1 << i
        dup[:, k:2*k] = dup[:, :k] | (union[:, :k] & R[:,i,None])
        union[:, k:2*k] = union[:, :k] | R[:,i,None]
    cross = union[:,U] & W
    ok = ((dup[:,U] & cross)==0) & (~two | ((O&U)==0) | ((I&W)==0))
    score = np.zeros(len(batch), dtype=int)
    for a in range(4):
        single = ok & (cross == 1 << a)
        for b in range(4,8):
            score += ((R[:,b] >> a)&1) * np.any(single[:,(U & (1<<b))!=0], axis=1)
    for j,s in enumerate(score):
        s = int(s)
        hist[s] += weights[start+j]
        banks[s].append(start+j)
print("8-side: reps tested",len(small),"normalized labeled sides",sum(weights),
      "optimistically witnessable out of 4 -> labeled count", sorted(hist.items()),
      "all-four reps",len(banks[4]), flush=True)

# For assembled pairs do NOT use a closure or contracted far vertex.
# Boolean Warshall computes actual reachability in the entire graph
# after every 0-, 1-, or 2-vertex deletion and each tested arc removal.
def assemble(d,f,p,q):
    R,O,I = d
    F,P,J = f
    n,m = len(R),len(F)
    rows = list(R)+[r<<n for r in F]
    def ids(s):
        return [i for i in range(s.bit_length()) if s>>i&1]
    for i,u in enumerate(ids(O)):
        rows[u] |= 1 << (n+ids(J)[p[i]])
    for i,u in enumerate(ids(P)):
        rows[n+u] |= 1 << ids(I)[q[i]]
    return tuple(rows)

n = 18
bits = np.array([1<<i for i in range(n)], dtype=np.uint32)
D = [mask(c) for k in range(3) for c in combinations(range(n),k)]
alive = np.array([((1<<n)-1)^s for s in D], dtype=np.uint32)
present = (alive[:,None] & bits)!=0

def check(rows, all_arcs=False):
    tr = transpose(rows)
    arcs = [(u,v) for u in range(n) for v in range(n) if rows[u]>>v&1]
    assert all(min(r.bit_count(),c.bit_count())==3 and
               max(r.bit_count(),c.bit_count())==4 for r,c in zip(rows,tr))
    E = arcs if all_arcs else [(u,v) for u,v in arcs if
        rows[u].bit_count()==tr[v].bit_count()==4 and ((u<8)==(v<8))]
    if not all_arcs:
        assert len(E)==9
    base = np.tile(np.array(rows,dtype=np.uint32), (1+len(E),1))
    for j,(u,v) in enumerate(E,1):
        base[j,u] ^= bits[v]
    C = (base[:,None,:] | bits) & alive[None,:,None]
    for i in range(n):
        C |= np.where((C & bits[i])!=0, C[:,:,i,None], np.uint32(0))
    strong = bool(np.all((C[0]==alive[:,None]) | ~present))
    cert = {}
    if strong:
        for j,(u,v) in enumerate(E,1):
            ids = np.flatnonzero(present[:,u] & present[:,v] & ((C[j,:,u] & bits[v])==0))
            if len(ids):
                h = int(ids[0])
                cert[(u,v)] = (D[h], int(C[j,h,u]))
    return strong, cert

perms = list(permutations(range(3)))
pool = banks[max(hist)]
rng.shuffle(pool)
whole = Counter()
best = None
for z in range(32):
    d = small[pool[z % len(pool)]]
    while True:
        fs = complete(rng.choice(L5),rng.choice(ports(5)),rng.choice(L5),rng.choice(ports(5)))
        if fs:
            f = rng.choice(fs)
            break
    for p,q in product(perms,repeat=2):
        rows = assemble(d,f,p,q)
        strong,cert = check(rows)
        whole[len(cert) if strong else -1] += 1
        if strong and (best is None or len(cert)>best[0]):
            best = (len(cert), rows, sorted(cert.items()))
        if strong and len(cert)==9:
            ok, witnesses = check(rows,True)
            assert ok and len(witnesses)==sum(r.bit_count() for r in rows)
            print("COUNTEREXAMPLE row masks",rows,"strong deletion checks",len(D),
                  "every arc -> (deleted mask,reachable shore)",sorted(witnesses.items()),flush=True)
            raise SystemExit
print("32 selected 8+10 core pairs x all 36 port assignments;",
      "-1=not strong, otherwise exact internal critical count",sorted(whole.items()),
      "best (count,rows, arc -> (deleted mask,reachable shore))",best, flush=True)
```
