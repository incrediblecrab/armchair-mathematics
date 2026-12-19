```python
from itertools import combinations
from collections import Counter
import numpy as np

N = 20
ALL = (1 << N) - 1
H = np.fromiter((s for s in range(1 << N) if s.bit_count() == 10),
                dtype=np.int32, count=184756)
F = H[(H & 3) == 3]  # sets containing the fixed internal edge 0+ 0-
assert len(F) == 43758
EVEN = sum(1 << (2*i) for i in range(10))

def update(P, a, b, add):
    # Adding/deleting ab changes P(S) by +/- P(S\{a,b}) exactly when a,b in S.
    assert a < b
    v = P.reshape(-1, 2, 1 << (b-a-1), 2, 1 << a)
    dst, src = v[:, 1, :, 1, :], v[:, 0, :, 0, :]
    (np.add if add else np.subtract)(dst, src, out=dst)

def cross(P, pair):
    i, j = pair
    for s in (0, 1):
        update(P, 2*i+s, 2*j+s, False)
    for s in (0, 1):
        update(P, 2*i+s, 2*j+(s^1), True)

def run(n):
    B = set()
    for lo, m in ((0, n), (n, 10-n)):
        for t in range(m):
            B.add(tuple(sorted((lo+t, lo+(t+1) % m))))
    signed = [ij for ij in combinations(range(10), 2) if ij not in B]

    # Lexicographic Kruskal fixes the spanning tree unambiguously.
    parent = list(range(10))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    tree, cotree = [], []
    for i, j in signed:
        u, v = root(i), root(j)
        if u != v:
            tree.append((i, j))
            parent[u] = v
        else:
            cotree.append((i, j))
    assert (len(tree), len(cotree)) == (9, 26)
    diagnostic = (next((i, j) for i, j in cotree if i < n <= j),)

    def edge_groups(X):
        return (
            [(2*i, 2*i+1) for i in range(10)],
            [(2*i+s, 2*j+t) for i, j in sorted(B) for s in (0, 1) for t in (0, 1)],
            [(2*i+s, 2*j+(s ^ int((i, j) in X)))
             for i, j in signed for s in (0, 1)]
        )

    # Subset DP by edges, starting with the empty graph. Even for K20
    # every subset count is <= 19!! = 654729075, so int32 is exact.
    base = np.zeros(1 << N, dtype=np.int32)
    base[0] = 1
    groups = edge_groups(())
    assert tuple(map(len, groups)) == (10, 40, 70)
    for group in groups:
        for a, b in group:
            update(base, a, b, True)

    stats = {w: Counter() for w in (1, 2)}
    min_after = {1: None, 2: None}
    survivor_hist = Counter()
    print("base cycles", (n, 10-n), "tree", tree, flush=True)

    def examine(P, X):
        w = len(X)
        st = stats[w]
        q, r, c = P[F], P[F ^ 3], P[ALL ^ F]
        after = q - r
        assert np.all(after >= 0)
        forced = (q > 0) & (after == 0)
        hit = int(np.count_nonzero(forced & (c > 0)))
        eligible = (q > 0) & (c > 0)
        d = int(after[eligible].min())
        min_after[w] = d if min_after[w] is None else min(min_after[w], d)
        st["tested"] += 1
        st["sets_examined"] += len(F)
        st["eligible_sets"] += int(eligible.sum())
        st["forced_sets_without_complement_filter"] += int(forced.sum())
        st["witness_sets"] += hit
        st["survivors"] += int(hit != 0)

        # Besides survivors, measure one specified rejected graph per base
        # to distinguish the three edge types even if nobody passes.
        if not hit and X != diagnostic:
            return
        p, pc = P[H], P[ALL ^ H]
        mismatch = int(np.count_nonzero((p == 0) & (pc > 0)))
        live = H[(p > 0) & (pc > 0)]
        certs = []
        for group in edge_groups(X):
            found = []
            for a, b in group:
                em = (1 << a) | (1 << b)
                s = live[(live & em) == em]
                good = s[P[s] == P[s ^ em]]
                if good.size:
                    t = int(good[0])
                    found.append(((a, b), t, int(P[t]), int(P[t ^ em]), int(P[ALL ^ t])))
            certs.append(found)
        coverage = tuple(map(len, certs))
        if hit:
            survivor_hist[(w, mismatch, coverage)] += 1
        if X == diagnostic:
            bad = H[p == 0]
            print("diagnostic", X, "unmatchable ten-sets", len(bad),
                  "unmatchable nontransversals", int(np.count_nonzero(bad & (bad >> 1) & EVEN)),
                  "directed positivity mismatches", mismatch,
                  "coverage (internal, full, signed)", coverage,
                  "first certificates (edge, mask, P, P_without_endpoints, P_complement)",
                  [z[:1] for z in certs], flush=True)
            t = sum(1 << (2*i + int(i >= n)) for i in range(10))
            i, j = X[0]
            em = (1 << (2*i)) | (1 << (2*j+1))
            print("planted transversal", t, "edge", (2*i, 2*j+1),
                  "counts", (int(P[t]), int(P[t ^ em]), int(P[ALL ^ t])), flush=True)
        if not mismatch and coverage == (10, 40, 70):
            print("COUNTEREXAMPLE", (n, 10-n), "crossed", X, "certificates", certs, flush=True)

    for ix, ij in enumerate(cotree):
        one = base.copy()
        cross(one, ij)
        examine(one, (ij,))
        for kl in cotree[ix+1:]:
            two = one.copy()
            cross(two, kl)
            examine(two, (ij, kl))
    for w in (1, 2):
        print("weight", w, dict(stats[w]),
              "minimum deletion count on eligible fixed-edge sets", min_after[w], flush=True)
    assert (stats[1]["tested"], stats[2]["tested"]) == (26, 325)
    print("survivor histogram (weight, directed mismatches, coverage)", dict(survivor_hist), flush=True)

run(3)
run(5)
```
