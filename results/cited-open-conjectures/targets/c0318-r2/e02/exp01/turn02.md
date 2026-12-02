```python
from functools import cache
from collections import Counter
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

n = 11
chords = [(i, j) for i in range(n) for j in range(i+2, n)
          if (i, j) != (0, n-1)]
bit = {e: 1 << k for k, e in enumerate(chords)}
ear = bit[0, 2]
ears = sum(bit[e] for e in chords if e[1]-e[0] in (2, n-2))

@cache
def triang(i, j):
    if j <= i+1:
        return (0,)
    return tuple(a | b | bit.get((i, k), 0) | bit.get((k, j), 0)
                 for k in range(i+1, j)
                 for a in triang(i, k) for b in triang(k, j))

def ids(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def listing(t):
    return [chords[k] for k in ids(t)]

T = triang(0, n-1)
assert len(T) == len(set(T)) == 4862 and all(t.bit_count() == 8 for t in T)
freq = Counter(k for t in T for k in ids(t))
T = sorted(T, key=lambda t: (bool(t & ear), -sum(freq[k] for k in ids(t)), t))
index = {t: i for i, t in enumerate(T)}
m = sum(not (t & ear) for t in T)
s = len(T)-m
assert (m, s) == (3432, 1430)
O = (1 << m)-1
S = ((1 << s)-1) << m
ALL = O | S
pools = [sum(1 << i for i, t in enumerate(T) if t & (1 << k))
         for k in range(len(chords))]
ep = [pools[k] for k in ids(ears)]

def union_pools(t):
    p = 0
    for k in ids(t):
        p |= pools[k]
    return p

I = [union_pools(t) for t in T]
D = [ALL ^ p for p in I]
tt = np.array(T, dtype=np.uint64)
G = csr_matrix((tt[:m, None] & tt[None, m:]) == 0)
trans = []
for sign in (1, -1):
    for shift in range(n):
        trans.append([bit[tuple(sorted(((shift+sign*i) % n, (shift+sign*j) % n)))]
                      for i, j in chords])

def orbit(i):
    ks = list(ids(T[i]))
    return sum(1 << j for j in
               {index[sum(g[k] for k in ks)] for g in trans})

def hall(R, K):
    # A greedy matching saturating K is already maximum. Otherwise use HK.
    free = R
    partner = {}
    for j in ids(K):
        z = free & D[j]
        if not z:
            break
        b = z & -z
        partner[j] = b
        free ^= b
    else:
        return alternating(R, K, free, partner)
    rows, cols = list(ids(R)), list(ids(K >> m))
    if not rows:
        return 0, 0
    M = maximum_bipartite_matching(G[rows, :][:, cols], perm_type="column")
    free = R
    partner = {}
    for i, c in zip(rows, M):
        if c >= 0:
            j = m+cols[c]
            assert D[j] & (1 << i) and j not in partner
            partner[j] = 1 << i
            free ^= 1 << i
    return alternating(R, K, free, partner)

def alternating(R, K, free, partner):
    X = front = free
    unseen = K
    while front and unseen:
        more = 0
        for j in ids(unseen):
            if D[j] & front:
                more |= 1 << j
        unseen ^= more
        front = 0
        for j in ids(more):
            assert j in partner
            front |= partner[j]
        front &= ~X
        X |= front
    nu = len(partner)
    assert X.bit_count()-(K ^ unseen).bit_count() == R.bit_count()-nu
    return nu, X

def witness(X):
    xs = [T[i] for i in ids(X)]
    assert all(t & u for p, t in enumerate(xs) for u in xs[:p])
    N = {t for t in T[m:] if any(not (t & u) for u in xs)}
    F = xs + [t for t in T[m:] if t not in N]
    assert len(set(F)) == len(F) == len(xs)+s-len(N) > s
    assert all(t & u for p, t in enumerate(F) for u in F[:p])
    print("COUNTEREXAMPLE n,star,|X|,|N|,|F|:", n, (0, 2), len(xs), len(N), len(F))
    print("X:", [listing(t) for t in xs], flush=True)
    raise SystemExit

def pack(R, K, A):
    # Singles for A; then disjoint-chord classes. Any uncovered item is
    # an outsider, since K gets first choice of a slot in each class.
    P = (R & ~A) | K
    fav = max(ep, key=lambda e: (e & P & O).bit_count())
    for left in range(s-A.bit_count(), 0, -1):
        if P.bit_count() <= left:
            return 0
        q = P & K or P & fav or P
        b = q & -q
        P ^= b
        v = P & D[b.bit_length()-1]
        while v:
            q = v & fav or v
            b = q & -q
            P ^= b
            v &= D[b.bit_length()-1]
    assert not P & K
    return P

class Budget(Exception):
    pass

stats = Counter()

def search(R, K, A, deadline):
    if monotonic() >= deadline:
        raise Budget
    stats["nodes"] += 1
    h = s-K.bit_count()
    if A.bit_count() > h:
        witness(A)
    if R.bit_count() <= h:
        stats["count_leaves"] += 1
        return
    B = pack(R, K, A)
    if not B:
        stats["packing_leaves"] += 1
        return
    nu, X = hall(R, K)
    if R.bit_count()-nu <= h:
        stats["matching_leaves"] += 1
        return
    assert not A & ~X
    if not any(D[i] & X for i in ids(X)):
        witness(X)
    if X != R:
        # Removing chosen outsiders outside X frees at least one distinct
        # matched star member per removal, none blocked by X.
        B &= X
        if not B:
            stats["packing_after_hall"] += 1
            return
    stats["branches"] += 1
    anchor = (A & -A).bit_length()-1
    for i in sorted(ids(B), key=lambda i: (
            anchor >= 0 and not T[i] & T[anchor] & ears,
            (X & D[i]).bit_count(), -i), reverse=True):
        search(X & I[i], K & I[i], A | (1 << i), deadline)
        X ^= 1 << i

end = monotonic()+245
nu, X = hall(O, S)
print("n=11 root outsiders, star, matching, deficiency, |alternating X|:",
      m, s, nu, m-nu, X.bit_count(), flush=True)

noear = [O & I[i] & ~union_pools(T[i] & ears) for i in range(m)]
print("unordered outsider pairs sharing a chord but no ear:",
      sum(q.bit_count() for q in noear)//2, flush=True)

B = pack(O, S, 0)
print("root packing residual outsiders:", B.bit_count(), flush=True)
first = min(ids(B or O), key=lambda i: (I[i].bit_count(), i))
seeds = sorted(ids(noear[first]), key=lambda j: ((I[first] & I[j]).bit_count(), j))
for j in dict.fromkeys((seeds[0], seeds[len(seeds)//2], seeds[-1])):
    P = I[first] & I[j]
    R, K, A = P & O, P & S, (1 << first) | (1 << j)
    nu, X = hall(R, K)
    stats.clear()
    try:
        search(R, K, A, min(end, monotonic()+5))
        status = "EXHAUSTED"
    except Budget:
        status = "TIMEOUT"
    print("seed ids", first, j, "chords", listing(T[first]), listing(T[j]),
          "|R|,|K|,nu,relaxed gain:", R.bit_count(), K.bit_count(), nu,
          R.bit_count()-nu+K.bit_count()-s, status, dict(stats), flush=True)

# The remaining universe is dihedrally invariant. After a complete anchored
# search, every image of that anchor can be excluded globally, even images
# lying in S: rotating a larger family preserves its cardinality. Search the
# anchor in the FULL remaining universe, not merely in its root Hall set.
stats.clear()
rem = ALL
done = []
try:
    while True:
        if monotonic() >= end:
            raise Budget
        R, K = rem & O, rem & S
        nu, X = hall(R, K)
        if R.bit_count()-nu <= s-K.bit_count():
            reason = "root Hall bound"
            break
        if not any(D[i] & X for i in ids(X)):
            witness(X)
        B = pack(X, K, 0)
        if not B:
            reason = "root disjoint-class cover"
            break
        i = min(ids(B), key=lambda i: ((rem & I[i]).bit_count(), i))
        g = orbit(i)
        assert not g & ~rem
        search(R & I[i], K & I[i], 1 << i, end)
        done.append(i)
        rem ^= g
        if len(done) <= 3 or len(done) % 10 == 0:
            print("exhausted anchor orbits:", len(done), "remaining triangulations:",
                  rem.bit_count(), "nodes:", stats["nodes"], flush=True)
    print("UNRESTRICTED n=11 EXHAUSTED; maximum gain 0; maximum size", s,
          "final prune:", reason, "exhausted anchor ids:", done, dict(stats), flush=True)
except Budget:
    print("UNRESTRICTED n=11 TIMEOUT; exhausted anchor ids:", done,
          "remaining triangulations:", rem.bit_count(), "partial stats:", dict(stats),
          flush=True)
```
