```python
from collections import Counter
from itertools import combinations
from math import comb

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

orders = {
    "increasing": list(range(1, 12)),
    "odds_then_evens": [1, 3, 5, 7, 9, 11, 2, 4, 6, 8, 10],
    "outside_in": [1, 11, 2, 10, 3, 9, 4, 8, 5, 7, 6],
}
cube = np.arange(2048, dtype=np.int32)
pop = np.array([i.bit_count() for i in range(2048)], dtype=np.int32)
target = comb(11, 4) + 1
four_sets = cube[pop == 4]

for name, order in orders.items():
    priority = {x: j for j, x in enumerate(order)}
    keep = np.ones(2048, dtype=bool)
    forbidden = []
    for S in combinations(range(1, 12), 5):
        bits = [1 << (x - 1) for x in S]
        s = sum(bits)
        last = max(range(5), key=lambda j: priority[S[j]])
        t = sum(bits[last % 2::2])
        forbidden.append((s, t))
        keep &= (cube & s) != t

    F = cube[keep]
    n = len(F)
    assert len(forbidden) == 462 and n == 562
    assert all(len(np.unique(F & s)) == 31 for s, _ in forbidden)
    assert all(len(np.unique(F & s)) == 16 for s in four_sets)

    widths = Counter()
    best = -1
    best_flips = []
    rank_attains_width = 0
    for r in range(1024):
        X = F ^ r
        lt = (X[:, None] & X[None, :]) == X[:, None]
        np.fill_diagonal(lt, False)
        nxt = maximum_bipartite_matching(csr_matrix(lt), perm_type="column")
        left = np.flatnonzero(nxt >= 0)
        right = nxt[left]
        assert len(np.unique(right)) == len(left) and lt[left, right].all()
        prev = np.full(n, -1, dtype=np.int32)
        prev[right] = left
        w = n - len(left)

        # The matching gives w chains. Independently certify the lower bound
        # by extracting w pairwise incomparable masks via alternating reachability.
        zl = nxt < 0
        zr = np.zeros(n, dtype=bool)
        front = np.flatnonzero(zl)
        while front.size:
            new_r = lt[front].any(axis=0) & ~zr
            zr |= new_r
            back = prev[new_r]
            assert (back >= 0).all()
            front = back[~zl[back]]
            zl[front] = True
        a = np.flatnonzero(zl & ~zr)
        assert len(a) == w and not lt[np.ix_(a, a)].any()

        widths[w] += 1
        ranks = np.bincount(pop[X], minlength=12)
        rank_attains_width += int(ranks.max() == w)
        if w > best:
            best, best_flips = w, []
            chains = []
            for start in np.flatnonzero(prev < 0):
                chain = []
                i = start
                while i >= 0:
                    chain.append(int(X[i]))
                    i = nxt[i]
                chains.append(chain)
            assert len(chains) == w
            assert sorted(x for chain in chains for x in chain) == sorted(X.tolist())
            best_A = sorted(X[a].tolist())
            best_chain_sizes = dict(sorted(Counter(map(len, chains)).items()))
            best_ranks = ranks.tolist()
        if w == best:
            best_flips.append(r)

    r0 = best_flips[0]
    A = np.array(best_A, dtype=np.int32)
    assert all(not np.any((A & s) == (t ^ (r0 & s))) for s, t in forbidden)
    vc_witness = next((int(s) for s in four_sets if len(np.unique(A & s)) == 16), None)
    print(name, "survivors", n, "flips", sum(widths.values()), flush=True)
    print("width:frequency", sorted(widths.items()))
    print("maximum", best, "shortfall_to_331", target - best,
          "maximizing_flip_count", len(best_flips), "first_16", best_flips[:16])
    print("first_best_R", [i + 1 for i in range(11) if r0 >> i & 1],
          "matching_size", n - best, "chain_length:count", best_chain_sizes)
    print("class_rank_sizes_at_first_best", best_ranks,
          "antichain_rank:count", sorted(Counter(map(int.bit_count, best_A)).items()),
          "shattered_four_mask", vc_witness,
          "flips_where_one_rank_attains_width", rank_attains_width, flush=True)
    if best >= target:
        print("COUNTEREXAMPLE masks (bit i-1 denotes element i):", best_A, flush=True)
```
