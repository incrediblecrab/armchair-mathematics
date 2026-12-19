```python
import numpy as np
from collections import Counter

A = 2 * np.eye(7, dtype=int)
for i, j in [(1,3), (3,4), (4,5), (5,6), (6,7), (2,4)]:
    A[i-1, j-1] = A[j-1, i-1] = -1
I = np.eye(7, dtype=int)

def orbit(start, moves):
    states, index, parent, length, simple = [start], {start: 0}, [None], [0], []
    for p, v in enumerate(states):
        row = []
        for i, b in enumerate(moves(v)):
            if b not in index:
                index[b] = len(states)
                states.append(b)
                parent.append((p, i))
                length.append(length[p] + 1)
            row.append(index[b])
        simple.append(row)
    return states, np.array(simple), parent, np.array(length)

def lower_table(simple, parent):
    # Subwords of u_Q = s_i u_B project to lower(B) union s_i lower(B).
    n = len(parent)
    below = np.zeros((n, n), dtype=bool)
    below[0, 0] = True
    for q in range(1, n):
        b, i = parent[q]
        below[q] = below[b] | below[b, simple[:, i]]
    return below

roots = list(map(tuple, I))
seen = set(roots)
for r in roots:
    v = np.array(r)
    for i, k in enumerate(A @ v):
        b = v.copy()
        b[i] -= k
        t = tuple(b)
        if t not in seen:
            seen.add(t)
            roots.append(t)
R = np.array(sorted((r for r in roots if min(r) >= 0), key=lambda r: (sum(r), r)))
assert R.shape == (63, 7)
RA = R @ A

def projection(i, fixed):
    def moves(v):
        a = np.array(v)
        return (tuple(a - a[k]*A[k]) for k in range(7))
    states, simple, parent, rank = orbit(tuple(I[i]), moves)
    below = lower_table(simple, parent)
    idx = {v: p for p, v in enumerate(states)}
    V = np.array(states)
    T = np.empty((len(V), 63), dtype=int)
    for k, r in enumerate(R):
        images = V - (V @ r)[:, None] * RA[k]
        T[:, k] = [idx[tuple(v)] for v in images]
    assert np.all((T == np.arange(len(V))[:, None]).sum(axis=1) == fixed)
    defect = np.array([b[T].sum(axis=1) - (fixed+h) for b, h in zip(below, rank)])
    assert np.all(defect[below] >= 0)
    return simple, below, T, defect

S1, B1, T1, D1 = projection(0, 30)
S2, B2, T2, D2 = projection(1, 21)
def flag_moves(v):
    a, b = v
    return zip(S1[a], S2[b])
F, S, parent, rank = orbit((0, 0), flag_moves)
n = len(F)
assert (len(S1), len(S2), n, rank.max()) == (126, 576, 4032, 48)
a, b = np.array(F).T
index = np.full((len(S1), len(S2)), -1, dtype=int)
index[a, b] = np.arange(n)
T = index[T1[a], T2[b]]
assert T.min() >= 0
assert np.all((T == np.arange(n)[:, None]).sum(axis=1) == 15)
assert np.all(T[T, np.arange(63)] == np.arange(n)[:, None])
B = lower_table(S, parent)
packed = np.packbits(B, axis=1, bitorder="little")

# A regular weight identifies the actual group element, not just its flag.
suffix = [j for k in range(3, 8) for j in range(k, 2, -1)]
M = np.empty((n, 7), dtype=int)
v = np.ones(7, dtype=int)
for j in reversed(suffix):
    v = v - v[j-1]*A[j-1]
M[0] = v
for p in range(1, n):
    h, i = parent[p]
    M[p] = M[h] - M[h, i]*A[i]
pair = M @ R.T
assert np.all((pair < 0).sum(axis=1) == 15 + rank)
up = pair > 0
assert np.array_equal(up, rank[T] > rank[:, None])
eligible = up.copy()
for k in range(63):
    product = M - pair[:, k, None]*RA[k]
    eligible[:, k] &= np.all(product == M[T[:, k]], axis=1)

def word(p):
    letters = []
    while p:
        p, i = parent[p]
        letters.append(i+1)
    return ''.join(map(str, letters + suffix))

def labels(mask):
    return [''.join(map(str, R[k])) for k in np.flatnonzero(mask)]

totals, survivors, covers, veto, positive_veto = (Counter() for _ in range(5))
best = None
for q in range(n):
    first, second = B1[a[q], a], B2[b[q], b]
    bound = first & second
    assert np.array_equal(bound, B[q])
    L = 15 + rank[q]
    degree = bound[T].sum(axis=1, dtype=np.int16)
    assert degree[q] == L and np.all(degree[bound] >= L)
    zero = bound & (degree == L)
    positive = bound & (degree > L)
    totals['comparable'] += int(bound.sum())
    totals['zero'] += int(zero.sum())
    if not positive.any():
        continue
    totals['tops_with_positive'] += 1
    # Union of lower ideals of all positive flags: no neighbor assumption.
    has_witness = np.unpackbits(np.bitwise_or.reduce(packed[positive], axis=0),
                                bitorder="little", count=n).astype(bool)
    decisive = np.flatnonzero(zero & has_witness)
    totals['decisive_tops'] += int(bool(len(decisive)))
    totals['decisive'] += len(decisive)
    for p in decisive:
        dest, e = T[p], eligible[p]
        good = e & positive[dest]
        ng = int(good.sum())
        nc = int((good & (rank[dest] == rank[p]+1)).sum())
        survivors[ng] += 1
        covers[nc] += 1
        v1 = e & first[dest] & ~second[dest]
        v2 = e & second[dest] & ~first[dest]
        pv1 = v1 & (D1[a[q], a[dest]] > 0)
        pv2 = v2 & (D2[b[q], b[dest]] > 0)
        veto[bool(v1.any()), bool(v2.any())] += 1
        positive_veto[bool(pv1.any()), bool(pv2.any())] += 1
        totals['counterexamples'] += int(ng == 0)
        available = e & bound[dest]
        score = (ng == 0, bool(pv1.any() and pv2.any()),
                 bool(v1.any() and v2.any()), -ng, -int(available.sum()), -int(L))
        if best is None or score > best[0]:
            hidden = np.flatnonzero(up[p] & ~e & positive[dest])
            z = dest[hidden[0]] if len(hidden) else np.flatnonzero(positive & B[:, p])[0]
            assert B[z, p] and bound[z] and degree[z] > L
            best = (score, {
                'x': word(p), 'w': word(q), 'z': word(z),
                'length_w': int(L), 'degree_x': int(degree[p]), 'degree_z': int(degree[z]),
                'hidden_left_root_to_witness_coset': labels(np.arange(63) == hidden[0]) if len(hidden) else [],
                'all_eligible_under_both_(root,degree,length_jump)': [
                    (labels(np.arange(63) == k)[0], int(degree[dest[k]]),
                     int(rank[dest[k]]-rank[p])) for k in np.flatnonzero(available)],
                'passes_1_only': labels(v1), 'passes_2_only': labels(v2),
                'positive_under_1_but_fails_2': labels(pv1),
                'positive_under_2_but_fails_1': labels(pv2),
            })

print('tops:', n, 'totals:', dict(totals))
print('positive eligible products per decisive pair:', sorted(survivors.items()))
print('positive eligible covers per decisive pair:', sorted(covers.items()))
print('veto directions (1-only exists, 2-only exists):', sorted(veto.items()))
print('same, requiring positive defect under the admitting projection:', sorted(positive_veto.items()))
print('certificate (words multiply left to right; root digits in node order 1..7):', best[1] if best else None)
```
