```python
import numpy as np
from collections import Counter

# Paper numbering: chain 1-2-3-4-5-6-7, with 8 attached to 3.
A = 2 * np.eye(8, dtype=np.int32)
for i, j in [(i, i+1) for i in range(6)] + [(2, 7)]:
    A[i, j] = A[j, i] = -1
rho = np.ones(8, dtype=np.int32)
omega = np.eye(8, dtype=np.int32)[0]

def simple(v, i):  # v in Dynkin labels
    return v - v[i] * A[i]

def key(v):
    return tuple(v.tolist())

def wordstr(w):
    return ''.join(str(i+1) for i in w) or 'e'

# Generate all roots in simple-root coordinates.
roots = [np.eye(8, dtype=np.int32)[0]]
seen = {key(roots[0])}
for r in roots:
    for i, pairing in enumerate(r @ A):
        s = r.copy()
        s[i] -= pairing
        k = key(s)
        if k not in seen:
            seen.add(k)
            roots.append(s)
R = np.array(sorted((key(r) for r in roots if np.all(r >= 0)),
                    key=lambda r: (sum(r), r)), dtype=np.int32)
H = R @ A
assert len(roots) == 240 and len(R) == 120

# BFS on omega_1 gives shortest words u_a. The regular marker u_a(rho)
# identifies the actual element, not merely its parabolic coset.
orbit, mark, words = [omega], [rho], [()]
index = {key(omega): 0}
parent, letter, steps = [-1], [-1], []
for a, v in enumerate(orbit):
    row = []
    for i in range(8):
        s = simple(v, i)
        k = key(s)
        if k not in index:
            index[k] = len(orbit)
            orbit.append(s)
            mark.append(simple(mark[a], i))
            words.append((i,) + words[a])
            parent.append(a)
            letter.append(i)
        row.append(index[k])
    steps.append(row)
V, U, S = np.array(orbit), np.array(mark), np.array(steps)
rank = np.array(list(map(len, words)))
n = len(V)
assert (n, int(rank.max())) == (2160, 78)
assert np.array_equal((U @ R.T < 0).sum(axis=1), rank)

# B[b] is the set of cosets of subwords of a reduced word for u_b.
# Prepending s_i either omits it or applies it to a previous subword.
B = np.zeros((n, n), dtype=bool)
B[0, 0] = True
for b in range(1, n):
    p, i = parent[b], letter[b]
    B[b] = B[p] | B[p, S[:, i]]
assert B.diagonal().all() and B[-1].all()
assert not (B & (rank[None, :] > rank[:, None])).any()

to = np.empty((n, 120), dtype=np.intp)
direct = np.empty((n, 120), dtype=bool)
for t, (r, h) in enumerate(zip(R, H)):
    dest = V - (V @ r)[:, None] * h
    to[:, t] = [index[tuple(v)] for v in dest.tolist()]
    direct[:, t] = np.all(U - (U @ r)[:, None] * h == U[to[:, t]], axis=1)
    assert np.array_equal(to[to[:, t], t], np.arange(n))
fixed = to == np.arange(n)[:, None]
assert np.all(fixed.sum(axis=1) == 42) and not (direct & fixed).any()
up = rank[to] > rank[:, None]
eligible = up & direct

def bits(mask):
    return int.from_bytes(np.packbits(mask, bitorder='little').tobytes(), 'little')

def unbits(x):
    return np.unpackbits(np.frombuffer(x.to_bytes((n+7)//8, 'little'), dtype=np.uint8),
                         bitorder='little', count=n).astype(bool)

below = list(map(bits, B))
floor, counts, multiplicity, min_gain = Counter(), Counter(), Counter(), Counter()
decisive_tops, decisive_starts = set(), set()
hit = sample = sample_score = None
for b, inside in enumerate(B):
    L = 42 + int(rank[b])
    # Each entry counts labels, including the 42 fixing labels separately.
    deg = inside[to].sum(axis=1)
    assert deg[b] == L and np.all(deg[inside] >= L)
    pos = inside & (deg > L)
    zero = inside & (deg == L)
    closure = 0
    for p in np.flatnonzero(pos):
        closure |= below[p]
    decisive = zero & unbits(closure)
    floor['positive' if pos[0] else 'decisive' if decisive[0] else 'no_witness'] += 1
    counts['off_floor_comparable'] += int(inside[1:].sum())
    counts['off_floor_zero'] += int(zero[1:].sum())
    for a in np.flatnonzero(decisive[1:]) + 1:
        a = int(a)
        counts['off_floor_decisive'] += 1
        decisive_tops.add(b)
        decisive_starts.add(a)
        positive_landing = pos[to[a]]
        det = np.flatnonzero(eligible[a] & positive_landing)
        fail = np.flatnonzero(up[a] & ~direct[a] & positive_landing)
        multiplicity[len(det)] += 1
        counts['decisive_with_failed_positive_lift'] += int(bool(len(fail)))
        counts['failed_upward_positive_labels_at_decisive_starts'] += len(fail)
        if not len(det):
            if hit is None:
                p = int(np.flatnonzero(pos & B[:, a])[0])
                hit = (a, b, p)
            continue
        gain = int((rank[to[a, det]] - rank[a]).min())
        min_gain[gain] += 1
        score = (not (len(fail) and len(det) == 1), not len(fail), -gain,
                 len(det), L, int(rank[a]), a, b)
        if sample_score is None or score < sample_score:
            sample_score = score
            sample = (a, b, int(to[a, det[0]]))

print("floor:", dict(floor))
print("off-floor:", dict(counts))
print("distinct decisive tops/starts:", len(decisive_tops), len(decisive_starts))
print("off-floor detector multiplicity:", sorted(multiplicity.items()))
print("least detecting length gain:", sorted(min_gain.items()))
print("counterexamples:", multiplicity[0])

# Independent audit of the first hit, or a decisive near miss if no hit.
# Work with full E8 elements. Test Bruhat membership by greedily stripping
# left descents along the FULL reduced word of the top.
def leq_full(markers, topword):
    v = np.atleast_2d(markers).copy()
    for i in topword:
        v -= np.minimum(v[:, i], 0)[:, None] * A[i]
    return np.all(v == rho, axis=1)

def reflected(v):
    return v - (R @ v)[:, None] * H

Jword, vJ = (), rho.copy()
while any(vJ[i] > 0 for i in range(1, 8)):
    i = next(i for i in range(1, 8) if vJ[i] > 0)
    vJ = simple(vJ, i)
    Jword = (i,) + Jword
assert len(Jword) == 42
M = np.empty_like(U)
M[0] = vJ
for b in range(1, n):
    M[b] = simple(M[parent[b]], letter[b])
assert np.array_equal((M @ R.T < 0).sum(axis=1), rank + 42)

case = hit if hit is not None else sample
if case is not None:
    a, b, p = case
    wa, wb, wp = (words[k] + Jword for k in case)
    L = len(wb)
    print("AUDIT:", "COUNTEREXAMPLE" if hit is not None else "near miss")
    print("shared reduced suffix w_J:", wordstr(Jword))
    print("reduced prefixes (start,top,witness), rightmost acts first:",
          tuple(wordstr(words[k]) for k in case))
    print("full lengths (start,top,witness):", tuple(int(rank[k])+42 for k in case))
    assert leq_full(M[a], wp)[0] and leq_full(M[p], wb)[0]
    E = reflected(M[a])
    inside_full = leq_full(E, wb)
    lens = (E @ R.T < 0).sum(axis=1)
    # Right descents at the actual endpoint: t X_a(alpha_j) must be
    # negative for every j in J, independently of the orbit-marker test.
    images = np.eye(8, dtype=np.int32)[1:].copy()
    for i in reversed(wa):
        images[:, i] -= images @ A[:, i]
    t_images = images[None, :, :] - (H @ images.T)[:, :, None] * R[:, None, :]
    maximal = np.all(t_images.sum(axis=2) < 0, axis=1)
    actual = inside_full & maximal & (lens > len(wa))
    assert np.array_equal(inside_full, B[b, to[a]])
    assert np.array_equal(actual, B[b, to[a]] & eligible[a])
    dstart = int(inside_full.sum())
    witness_mask = leq_full(reflected(M[p]), wb)
    print("d(start), ell(top), d(witness):", dstart, L, int(witness_mask.sum()))
    assert dstart == L < witness_mask.sum()
    print("eligible labels: (positive root in simple coordinates, length gain, full degree)")
    for t in np.flatnonzero(actual):
        mask = leq_full(reflected(E[t]), wb)
        c = to[a, t]
        assert np.array_equal(E[t], M[c])
        assert np.array_equal(mask, B[b, to[c]])
        print(key(R[t]), int(lens[t]-len(wa)), int(mask.sum()))
        if hit is not None:
            assert mask.sum() == L
    pos = B[b] & (B[b, to].sum(axis=1) > L)
    failed = np.flatnonzero(up[a] & pos[to[a]] & ~direct[a])
    if len(failed):
        t = failed[0]
        c = to[a, t]
        assert not maximal[t] and inside_full[t]
        fdeg = int(leq_full(reflected(E[t]), wb).sum())
        assert fdeg > L
        print("failed positive lift: root, actual length, maximal length, full degree, maximal prefix:",
              key(R[t]), int(lens[t]), int(rank[c]+42), fdeg, wordstr(words[c]))
```
