```python
from collections import Counter, deque
from functools import cache
from itertools import combinations
import base64
import hashlib
import struct
import zlib
import numpy as np

n = 13
full = (1 << n) - 1
chords = [(a, b) for a, b in combinations(range(n), 2) if 1 < b-a < n-1]
bit = {c: 1 << k for k, c in enumerate(chords)}
ear = bit[1, 12]
ears = sum(bit[c] for c in chords if c[1]-c[0] in (2, n-2))
assert len(chords) == 65

@cache
def triang(a, b):
    if b-a <= 2:
        return (0,)
    out = []
    for c in range(a+1, b):
        sides = bit.get((a, c), 0) | bit.get((c, b), 0)
        out.extend(sides | x | y for x in triang(a, c) for y in triang(c, b))
    return tuple(out)

def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

perm = [bit[tuple(sorted(((a+1) % n, (b+1) % n)))] for a, b in chords]
masks = set(triang(0, n-1))
assert len(masks) == 58786 and all(x.bit_count() == 10 for x in masks)
orbits, seen = [], set()
for x in sorted(masks):
    if x in seen:
        continue
    orbit = []
    y = x
    for _ in range(n):
        orbit.append(y)
        y = sum(perm[k] for k in indices(y))
    assert y == x == min(orbit) and len(set(orbit)) == n
    orbits.append(orbit)
    seen.update(orbit)
N = len(orbits)
assert N == 4522 and seen == masks
e = np.array([(o[0] & ears).bit_count() for o in orbits], dtype=np.uint8)
assert e.tolist() == [sum(bool(x & ear) for x in o) for o in orbits]
assert int(e.sum()) == 16796

def rot(x, r):
    return ((x << r) | (x >> (n-r))) & full

# The internal graph of an orbit is specified by the neighbors of rotation 0.
types, tid = np.unique(
    [sum(1 << r for r in range(1, n) if o[0] & o[r]) for o in orbits],
    return_inverse=True)
omega = np.zeros((len(types), full+1), dtype=np.uint8)
root_cliques = []
for t, h in enumerate(types.tolist()):
    adj = [rot(h, r) for r in range(n)]
    dp = [0] * (full+1)
    K = []
    for s in range(1, full+1):
        b = s & -s
        rest = s ^ b
        dp[s] = max(dp[rest], 1 + dp[rest & adj[b.bit_length()-1]])
        if s & 1 and dp[s] == s.bit_count():
            K.append(s)
    omega[t] = dp
    root_cliques.append(K)
single = omega[tid, full]
marked = single > e
assert np.all(single >= e)
print("singletons (ears, clique number): count",
      sorted(Counter(zip(e.tolist(), single.tolist())).items()))
print("marked", int(marked.sum()), "of", N, flush=True)

# R encodes the B-neighbors of A_0. Rotating B's labels preserves the
# block graph, so only one representative per cyclic shift of R is needed.
allR = np.arange(full+1, dtype=np.uint16)
signatures, sid = np.unique(
    np.minimum.reduce([rot(allR, r) for r in range(n)]), return_inverse=True)
shift = [rot(signatures, r) for r in range(n)]
W = np.empty((len(types), len(types), len(signatures)), dtype=np.uint8)
for a, K in enumerate(root_cliques):
    pos = {k: i for i, k in enumerate(K)}
    common = np.empty((len(K), len(signatures)), dtype=np.uint16)
    sizes = np.array([k.bit_count() for k in K], dtype=np.uint8)[:, None]
    for i, k in enumerate(K):
        r = k.bit_length()-1
        common[i] = signatures if k == 1 else common[pos[k ^ (1 << r)]] & shift[r]
    for b in range(len(types)):
        # A clique either lies in B or rotates to one whose A-part contains A_0.
        W[a, b] = np.maximum(omega[b, full],
                             (sizes + omega[b][common]).max(axis=0))

inc = [[0] * N for _ in chords]
for j, o in enumerate(orbits):
    for r, x in enumerate(o):
        for k in indices(x):
            inc[k][j] |= 1 << r
inc = np.array(inc, dtype=np.uint16)
def pair_row(i):
    R = np.bitwise_or.reduce(inc[list(indices(orbits[i][0]))], axis=0)
    return W[tid[i], tid, sid[R]]

G = np.empty((N, N), dtype=bool)
for i in range(N):
    w = pair_row(i)
    q = e[i] + e
    assert np.all(w >= q)
    G[i] = (w == q) & (marked[i] | marked)
np.fill_diagonal(G, False)
assert np.array_equal(G, G.T)
deg = G.sum(axis=1).tolist()
m = int(marked.sum())
print("incident pairs", N*(N-1)//2 - (N-m)*(N-m-1)//2,
      "tight edges", sum(deg)//2, "minimum marked degree",
      min(deg[i] for i in np.flatnonzero(marked)),
      "fan (index, degree)", (0, deg[0]), flush=True)

# Independent verifier: no rotations, signatures, or subset-DP tables.
def has_clique(block, target):
    adj = [sum(1 << j for j, y in enumerate(block) if j != i and x & y)
           for i, x in enumerate(block)]
    def search(P, k):
        while P.bit_count() >= k:
            if k == 1:
                return True
            b = P & -P
            P ^= b
            if search(P & adj[b.bit_length()-1], k-1):
                return True
        return False
    return search((1 << len(block))-1, target)

def solve():
    isolated = [i for i in range(N) if marked[i] and not deg[i]]
    if isolated:
        i = isolated[0]
        excess = pair_row(i).astype(int) - int(e[i]) - e.astype(int)
        for j in range(N):
            if j != i:
                assert has_clique(orbits[i] + orbits[j], int(e[i]+e[j])+1)
        print("ISOLATED MARKS", isolated, "first representative", orbits[i][0][0]
              if isinstance(orbits[i][0], tuple) else orbits[i][0],
              "first mark's independently checked partners", N-1,
              "pair excess histogram", sorted(Counter(np.delete(excess, i).tolist()).items()))
        return

    order = sorted(range(N), key=lambda i: (not marked[i], deg[i], i))
    priority = np.array(order)
    mate = [-1] * N
    free = np.ones(N, dtype=bool)
    for i in order:
        if marked[i] and free[i]:
            js = priority[free[priority] & G[i, priority]]
            if js.size:
                j = int(js[0])
                mate[i], mate[j] = j, i
                free[i] = free[j] = False
    left = np.flatnonzero(marked & free).tolist()
    print("uncovered by deterministic greedy", len(left), left[:30], flush=True)

    if left:
        # A perfect matching after making the unmarked vertices a clique
        # is equivalent to a tight matching saturating all marked vertices.
        H = G | ((~marked[:, None]) & (~marked[None, :]))
        np.fill_diagonal(H, False)
        opts = np.flatnonzero(~marked & free).tolist()
        for u, v in zip(opts[::2], opts[1::2]):
            mate[u], mate[v] = v, u

        def augment(root):
            base, p = list(range(N)), [-1]*N
            outer = [False]*N
            outer[root] = True
            Q = deque([root])
            def lca(a, b):
                path = set()
                while True:
                    a = base[a]
                    path.add(a)
                    if mate[a] < 0:
                        break
                    a = p[mate[a]]
                while base[b] not in path:
                    b = p[mate[base[b]]]
                return base[b]
            def trace(v, top, child, blossom):
                while base[v] != top:
                    blossom.add(base[v])
                    blossom.add(base[mate[v]])
                    p[v] = child
                    child, v = mate[v], p[mate[v]]
            while Q:
                v = Q.popleft()
                for u in np.flatnonzero(H[v]).tolist():
                    if base[v] == base[u] or mate[v] == u:
                        continue
                    if u == root or (mate[u] >= 0 and p[mate[u]] >= 0):
                        top = lca(v, u)
                        blossom = set()
                        trace(v, top, u, blossom)
                        trace(u, top, v, blossom)
                        for k in range(N):
                            if base[k] in blossom:
                                base[k] = top
                                if not outer[k]:
                                    outer[k] = True
                                    Q.append(k)
                    elif p[u] < 0:
                        p[u] = v
                        if mate[u] < 0:
                            while u >= 0:
                                v = p[u]
                                nxt = mate[v]
                                mate[u], mate[v] = v, u
                                u = nxt
                            return True, outer
                        outer[mate[u]] = True
                        Q.append(mate[u])
            return False, outer

        while -1 in mate:
            D = np.zeros(N, dtype=bool)
            for root in range(N):
                if mate[root] < 0:
                    ok, outer = augment(root)
                    if ok:
                        break
                    D |= outer
            else:
                S = H[D].any(axis=0) & ~D
                unseen = ~S
                components = []
                while unseen.any():
                    root = int(np.flatnonzero(unseen)[0])
                    unseen[root] = False
                    Q = [root]
                    for v in Q:
                        take = unseen & H[v]
                        unseen[take] = False
                        Q.extend(np.flatnonzero(take).tolist())
                    components.append(len(Q))
                odd = sum(x % 2 for x in components)
                assert odd > int(S.sum())
                print("TUTTE OBSTRUCTION: removed indices", np.flatnonzero(S).tolist(),
                      "component sizes", sorted(Counter(components).items()),
                      "odd components", odd)
                return

    pairs = [(i, j) for i, j in enumerate(mate) if i < j and G[i, j]]
    used = {v for pair in pairs for v in pair}
    assert len(used) == 2*len(pairs) and all(i in used for i in np.flatnonzero(marked))
    singles = [(i,) for i in range(N) if i not in used]
    hist = {1: Counter(), 2: Counter()}
    for block in singles + pairs:
        xs = [x for i in block for x in orbits[i]]
        q = sum(bool(x & ear) for x in xs)
        assert not has_clique(xs, q+1), block
        hist[len(block)][q] += 1
    subtotals = [sum(q*c for q, c in hist[k].items()) for k in (1, 2)]
    assert sum(subtotals) == 16796
    print("VERIFIED: singleton and pair counts", len(singles), len(pairs),
          "matching weight", sum(int(marked[i])+int(marked[j]) for i, j in pairs))
    print("clique number histograms", {k: sorted(h.items()) for k, h in hist.items()},
          "subtotals", subtotals, "unrestricted maximum", sum(subtotals))
    raw = b"".join(struct.pack("<HH", i, j) for i, j in pairs)
    print("sorted zero-based orbit-index pairs, little-endian uint16, SHA256",
          hashlib.sha256(raw).hexdigest())
    print("base64(zlib(pair bytes)):", base64.b64encode(zlib.compress(raw, 9)).decode())

solve()
```
