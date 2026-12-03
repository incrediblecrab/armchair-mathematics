```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
import numpy as np
from pysat.solvers import Minisat22

AP = ((0, 5), (1, 5), (1, 4), (2, 4), (2, 3))
MC = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5))
ranks = (1, 2, 3)

# A blue AP6 in a half is exactly a subsequence with one of these rank words.
bad = [p for p in product(ranks, repeat=6)
       if all(p[i] >= p[j] for i, j in AP)]
mask = [[sum(1 << b for b, p in enumerate(bad) if p[t] == r)
         for r in range(4)] for t in range(6)]
all_bits = (1 << len(bad)) - 1
hist = Counter()
by_mult = Counter()
best = [None, None]

def visit(w, counts, state, inv):
    if len(w) == 14:
        # For each 3, count 1s preceding the last 2 before that 3.
        ones = before_two = endpoints = 0
        for r in w:
            if r == 1:
                ones += 1
            elif r == 2:
                before_two = ones
            else:
                endpoints += before_two
        hist[endpoints] += 1
        by_mult[tuple(counts[1:])] += 1
        for slot, score in enumerate((endpoints, -endpoints)):
            key = (score, -inv, w)
            if best[slot] is None or key < best[slot]:
                best[slot] = key
        return
    for r in ranks:
        if counts[r] == 5 or state[5] & mask[5][r]:
            continue
        # Bit b of state[t] means that bad[b][:t] is already a subsequence.
        nxt = (all_bits,) + tuple(state[t] | (state[t-1] & mask[t-1][r])
                                  for t in range(1, 6))
        counts[r] += 1
        visit(w + (r,), counts, nxt, inv + sum(counts[r+1:]))
        counts[r] -= 1

visit((), [0]*4, (all_bits, 0, 0, 0, 0, 0), 0)
total = 3 * comb(14, 4) * comb(10, 5)
print("half words:", total, "AP-free:", sum(hist.values()),
      "survivors by multiplicities:", sorted(by_mult.items()))
print("endpoint-pair histogram:", sorted(hist.items()))
words = list(dict.fromkeys(key[2] for key in best if key is not None))

def triples(w):
    return sorted({(i, k) for i, j, k in combinations(range(14), 3)
                   if w[i] < w[j] < w[k]})

def name(w):
    return ''.join(map(str, w))

for score, neg_inv, w in (key for key in best if key is not None):
    assert len(triples(w)) == abs(score)
    assert not any(all(w[s[i]] >= w[s[j]] for i, j in AP)
                   for s in combinations(range(14), 6))
    print("retained:", name(w), "endpoint pairs:", abs(score), "inversions:", -neg_inv)

S = np.array(list(combinations(range(28), 6)), dtype=np.int16).T
assert S.shape == (6, comb(28, 6))

def direct_counts(red):
    mc = np.logical_and.reduce([red[S[i], S[j]] for i, j in MC])
    ap = np.logical_and.reduce([~red[S[i], S[j]] for i, j in AP])
    return int(mc.sum()), int(ap.sum())

def dp_counts(red):
    R = red.astype(np.int64)
    B = np.triu(1 - R, 1)
    L = Q = B
    for _ in range(4):
        L, Q = (B * (Q[::-1].cumsum(axis=0)[::-1] - Q),
                B * (L.cumsum(axis=1) - L))
    return int((np.linalg.matrix_power(R, 5) * R).sum()), int(L.sum())

for left, right in product(words, repeat=2):
    # Fixed red = -1; fixed blue = 0; cut variables = 1,...,196.
    D = np.zeros((28, 28), dtype=np.int16)
    for off, w in ((0, left), (14, right)):
        for i, j in combinations(range(14), 2):
            D[off+i, off+j] = -int(w[i] < w[j])
    D[:14, 14:] = np.arange(1, 197).reshape(14, 14)
    base = D == -1
    conflicts = [(i, k, x, z) for i, k in triples(left) for x, z in triples(right)]
    ap_lits = np.column_stack([D[S[i], S[j]] for i, j in AP])
    open_ap = ap_lits[(ap_lits >= 0).all(axis=1)]
    assert (open_ap > 0).any(axis=1).all()
    with Minisat22() as solver:
        for i, k, x, z in conflicts:
            solver.add_clause([-(14*k+x+1), -(14*i+z+1)])
        for row in open_ap.tolist():
            solver.add_clause([v for v in row if v])
        sat = solver.solve()
        if sat:
            positives = set(v for v in solver.get_model() if v > 0)
            red = base.copy()
            red[:14, 14:] = np.isin(D[:14, 14:], list(positives))
            counts = direct_counts(red)
            assert counts == dp_counts(red) == (0, 0)
            rows = [format(sum(int(red[i, j]) << (j-i-1) for j in range(i+1, 28)), 'x')
                    for i in range(28)]
            print("COUNTEREXAMPLE:", name(left), name(right), "red edges:", int(red.sum()),
                  "six-sets:", S.shape[1], "(red MC6, blue AP6):", counts)
            print("hex rows, least significant bit = next vertex:", ' '.join(rows))

    # Independent exhaustive check: index the rank-3 x rank-1 rectangle
    # by increasing positions on each side. In each row the red suffix
    # has length h, and these lengths are nonincreasing down the rows.
    K = [i for i in range(14) if left[i] == 3]
    X = [j for j in range(14) if right[j] == 1]
    shapes = zero = 0
    closest = None
    for inc in combinations_with_replacement(range(len(X)+1), len(K)):
        h = inc[::-1]
        cut = np.ones((14, 14), dtype=bool)
        for k, length in zip(K, h):
            cut[k, X[:len(X)-length]] = False
        for i, k, x, z in conflicts:
            if cut[k, x]:
                cut[i, z] = False
        red = base.copy()
        red[:14, 14:] = cut
        cycles, paths = dp_counts(red)
        assert cycles == 0
        shapes += 1
        zero += int(paths == 0)
        if closest is None or (paths, h) < closest:
            closest = (paths, h)
            closest_red = red
    assert shapes == comb(len(K)+len(X), len(K))
    assert bool(zero) == sat
    assert direct_counts(closest_red) == (0, closest[0])
    print("pair:", name(left), name(right), "SAT:", sat,
          "binary conflicts:", len(conflicts), "unblocked AP six-sets:", len(open_ap),
          "staircases:", shapes, "avoiders:", zero, "min blue AP6 and heights:", closest)
```
