```python
from functools import cache
from collections import Counter
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

n = 10
chords = [(i, j) for i in range(n) for j in range(i+2, n) if (i, j) != (0, n-1)]
bit = {e: 1 << k for k, e in enumerate(chords)}
ears = sum(bit[e] for e in chords if e[1]-e[0] in (2, n-2))
ear = bit[0, 2]

@cache
def triang(i, j):
    if j <= i+1:
        return (0,)
    return tuple(a | b | bit.get((i, k), 0) | bit.get((k, j), 0)
                 for k in range(i+1, j)
                 for a in triang(i, k) for b in triang(k, j))

def ids(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def card(m):
    return m.bit_count()

T = triang(0, n-1)
assert len(T) == len(set(T)) == 1430 and all(card(t) == 7 for t in T)
freq = [sum(bool(t & (1 << k)) for t in T) for k in range(len(chords))]
T = sorted(T, key=lambda t: (bool(t & ear), -sum(freq[k] for k in ids(t)), t))
m = sum(not (t & ear) for t in T)
s = len(T)-m
assert (m, s) == (1001, 429)
O = (1 << m)-1
S = ((1 << s)-1) << m
ALL = O | S
def listing(t):
    return [chords[k] for k in ids(t)]

# All intersection tests below use only the 35 interior chords.
D = [sum(1 << j for j, u in enumerate(T) if not t & u) for t in T]
I = [ALL ^ d for d in D]
ear_pools = [sum(1 << j for j in range(m) if T[j] & (1 << k)) for k in ids(ears)]
G = csr_matrix(np.array([[not (a & b) for b in T[m:]] for a in T[:m]], dtype=bool))

def hall(R, K):
    # K consists of the still-available star members. Return a maximum
    # matching size and an alternating-path maximum-deficiency outsider set.
    rows = list(ids(R))
    cols = list(ids(K >> m))
    if not rows or not cols:
        return 0, R
    M = maximum_bipartite_matching(G[rows, :][:, cols], perm_type="column")
    partner = {}
    X = 0
    for i, z in zip(rows, M):
        if z < 0:
            X |= 1 << i
        else:
            j = m + cols[z]
            assert D[i] & (1 << j) and j not in partner
            partner[j] = 1 << i
    nu = len(partner)
    front = X
    reached = 0
    while front:
        nb = 0
        for i in ids(front):
            nb |= D[i]
        more = nb & K & ~reached
        reached |= more
        front = 0
        for j in ids(more):
            assert j in partner
            front |= partner[j]
        front &= ~X
        X |= front
    assert card(X)-card(reached) == card(R)-nu
    return nu, X

def witness(X):
    xs = list(ids(X))
    assert all(T[i] & T[j] for p, i in enumerate(xs) for j in xs[:p])
    N = [t for t in T[m:] if any(not (t & T[i]) for i in xs)]
    F = [T[i] for i in xs] + [t for t in T[m:] if t not in setN] if False else None
    blocked = set(N)
    F = [T[i] for i in xs] + [t for t in T[m:] if t not in blocked]
    assert len(set(F)) == len(F) > s
    assert all(t & u for p, t in enumerate(F) for u in F[:p])
    print("COUNTEREXAMPLE n=10, star=(0,2), |X|, |N|, |F|:", len(xs), len(N), len(F))
    print("X chord lists:", [listing(T[i]) for i in xs], flush=True)
    raise SystemExit

def excess(R, K, A):
    # Pack the candidates into at most 429 classes of pairwise chord-disjoint
    # triangulations. Members of A get singleton classes. Any larger family
    # must take a residual outsider, giving a batch of exact exclude branches.
    P = (R & ~A) | K
    fav = max(ear_pools, key=lambda e: card(P & e))
    for _ in range(s-card(A)):
        if not P:
            break
        q = P & K or P & fav or P
        b = q & -q
        P ^= b
        avail = P & D[b.bit_length()-1]
        while avail:
            q = avail & fav or avail
            b = q & -q
            P ^= b
            avail &= D[b.bit_length()-1]
    assert not P & K
    return P

class Budget(Exception):
    pass

stats = Counter()

def search(R, K, A, deadline):
    if monotonic() >= deadline:
        raise Budget
    stats["nodes"] += 1
    h = s-card(K)
    if card(A) > h:
        witness(A)
    if card(R) <= h:
        stats["count_leaves"] += 1
        return
    nu, X = hall(R, K)
    if card(R)-nu <= h:
        stats["matching_leaves"] += 1
        return
    assert A & ~X == 0
    # Every outsider outside X is matched to a distinct vertex outside N_K(X).
    # Thus deleting those outsiders cannot decrease gain; A remains forced.
    if not any(D[i] & X for i in ids(X)):
        witness(X)
    B = excess(X, K, A)
    if not B:
        stats["packing_leaves"] += 1
        return
    stats["branched"] += 1
    anchor = (A & -A).bit_length()-1
    order = sorted(ids(B), key=lambda i: (
        anchor >= 0 and not (T[i] & T[anchor] & ears), card(D[i] & X), -i
    ), reverse=True)
    for i in order:
        b = 1 << i
        # Include i: every chord-disjoint partner is excluded. In the other
        # branch exclude i itself. The final all-excluded branch is packed.
        search(X & I[i], K & I[i], A | b, deadline)
        X ^= b
    stats["residual_exhausted"] += 1

nu, X = hall(O, S)
print("root: outsiders, star, matching, maximum deficiency, |alternating X|:",
      m, s, nu, m-nu, card(X), flush=True)

hist = Counter()
example = {}
for i in range(m):
    for j in ids((I[i] & O) >> (i+1)):
        j += i+1
        if T[i] & T[j] & ears:
            continue
        p = card(I[i] & I[j])
        hist[p] += 1
        example.setdefault(p, (i, j))
total = sum(hist.values())
median = next(p for p in sorted(hist) if sum(v for k, v in hist.items() if k <= p)*2 >= total)
print("outsider seed pairs sharing a chord but no ear:", total,
      "compatible total-pool size min/median/max:", min(hist), median, max(hist), flush=True)

end = monotonic()+235
for p in dict.fromkeys((min(hist), median, max(hist))):
    i, j = example[p]
    P = I[i] & I[j]
    R, K, A = P & O, P & S, (1 << i) | (1 << j)
    nu, X = hall(R, K)
    stats.clear()
    try:
        search(R, K, A, min(end, monotonic()+12))
        status = "EXHAUSTED"
    except Budget:
        status = "TIMEOUT"
    print("seed", listing(T[i]), listing(T[j]), "|R|, |K|, nu, gain bound:",
          card(R), card(K), nu, card(R)-nu-(s-card(K)),
          status, dict(stats), flush=True)

stats.clear()
try:
    search(O, S, 0, end)
    print("UNRESTRICTED n=10 EXHAUSTED; maximum gain 0; maximum size 429.", dict(stats))
except Budget:
    print("UNRESTRICTED n=10 TIMEOUT; only completed subtrees excluded.", dict(stats))
```
