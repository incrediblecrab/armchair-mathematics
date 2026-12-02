```python
from itertools import combinations
import numpy as np
import sympy as sp

edges = list(combinations(range(4), 2))
def graphic_rank(mask):
    components = [{i} for i in range(4)]
    for i, (a, b) in enumerate(edges):
        if mask & (1 << i):
            A = next(c for c in components if a in c)
            B = next(c for c in components if b in c)
            if A != B:
                components.remove(B)
                A.update(B)
    return 4 - len(components)

def pack(a, b, c, d):
    return a | (b << 6) | (c << 12) | (d << 18)

F = pack(1, 11, 33, 1)
hs = [pack(63, 11, 63, 3), pack(1, 63, 63, 7), pack(63, 63, 33, 5)]
big = pack(63, 63, 63, 3)
S = np.arange(1 << 21, dtype=np.int32)
bits = 1 << np.arange(21, dtype=np.int32)
gr = np.array([graphic_rank(i) for i in range(64)], dtype=np.int8)
pop = np.array([i.bit_count() for i in range(64)], dtype=np.int8)
def nr(a):
    return gr[a & 63] + gr[(a >> 6) & 63] + gr[(a >> 12) & 63] + pop[a >> 18]

rq = np.minimum(nr(S), nr(S | F) - 1)
parity = 1 - 2 * ((pop[S & 63] + pop[(S >> 6) & 63]
                    + pop[(S >> 12) & 63] + pop[S >> 18]) % 2)
for h in hs + [big]:
    assert all(rq[h | bit] > rq[h] for bit in bits if not (h & bit))
assert [int(rq[h]) for h in hs + [big]] == [9, 9, 9, 10]
assert all(rq[a & b] == 7 for a, b in combinations(hs, 2))

def direct(selected):
    # Rank table on every labeled subset, without any orbit compression.
    r = np.minimum(rq, 9)
    for h in selected:
        contained = (S & ~h) == 0
        r[contained] = np.minimum(r[contained], 8)
    closure = S.copy()
    for bit in bits:
        rr = r.reshape(-1, 2 * bit)
        cc = closure.reshape(-1, 2 * bit)
        cc[:, :bit] |= bit * (rr[:, :bit] == rr[:, bit:])
    flats = S[closure == S]
    layers = [flats[r[flats] == j] for j in range(10)]
    assert layers[0].tolist() == [0] and layers[-1].tolist() == [(1 << 21) - 1]

    # Theorem 4.9 via the minimum-new-element EL labeling.
    # State: terminal flat, previous label, previous step was an ascent, ascent count.
    ncovers = 0
    prev = None
    for k in range(1, 10):
        src, dst = layers[k-1:k+1]
        above = closure[src[:, None] | bits]
        diff = above ^ src[:, None]
        u, lab = np.nonzero((diff & -diff) == bits)
        dest_masks = above[u, lab]
        v = np.searchsorted(dst, dest_masks)
        assert np.array_equal(dst[v], dest_masks)
        ncovers += len(u)
        new = np.zeros((len(dst), 21, 2, 5), dtype=np.int64)
        if k == 1:
            new[v, lab, 0, 0] = 1
        else:
            both = prev.sum(axis=2)
            for ell in range(21):
                use = lab == ell
                if not use.any():
                    continue
                a, b = u[use], v[use]
                descending = both[:, ell+1:, :].sum(axis=1)
                np.add.at(new[:, ell, 0, :], b, descending[a])
                if k < 9 and ell:
                    ascending = prev[:, :ell, 0, :4].sum(axis=1)
                    np.add.at(new[:, ell, 1, 1:], b, ascending[a])
        prev = new
    gamma = prev.sum(axis=(0, 1, 2))
    assert gamma[0] == -parity[r == 9].sum(dtype=np.int64)
    return gamma, list(map(len, layers)), ncovers

records = {}
for size in range(4):
    for ids in combinations(range(3), size):
        records[ids] = direct([hs[i] for i in ids])
base = records[()][0]
assert base.tolist() == [10063, 2187534, 32288816, 67053442, 11574728]
for ids, (g, counts, _) in records.items():
    expected = base + sum((records[(i,)][0] - base for i in ids), np.zeros_like(base))
    assert np.array_equal(g, expected)
print("8 labeled subpackings: direct gamma agrees with additivity throughout")
for i in range(3):
    print("H", i+1, "swallowed", 1+records[()][1][8]-records[(i,)][1][8],
          "correction", (records[(i,)][0]-base).tolist())
g, counts, ncovers = records[(0, 1, 2)]
print("triple: flat counts by rank, covers, gamma:", counts, ncovers, g.tolist())
g_big, _, _ = direct([big])
assert g_big.tolist() == [6475, 1442698, 21449732, 44690164, 7726864]
print("rank-ten singleton: independent labeled check agrees")

t = sp.symbols("t")
P = sp.Poly(sum(int(c)*t**i for i, c in enumerate(g)), t)
Q = P.sqf_part()
st = Q.sturm()
def variations(seq):
    a = [v for v in seq if v]
    return sum(x != y for x, y in zip(a, a[1:]))
print("triple: squarefree degree, V(-inf), V(0):", Q.degree(),
      variations([(-1)**p.degree() * sp.sign(p.LC()) for p in st]),
      variations([sp.sign(p.eval(0)) for p in st]))
```
