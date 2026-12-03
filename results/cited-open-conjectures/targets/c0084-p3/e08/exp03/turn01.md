```python
from itertools import permutations, product, combinations
from collections import Counter
import numpy as np

def length(p):
    return sum(v < 0 for v in p) + sum(
        (u > v) + (-u > v) for i, u in enumerate(p) for v in p[i+1:]
    )

W = sorted((tuple(i*s for i, s in zip(p, signs))
            for p in permutations(range(1, 6))
            for signs in product((1, -1), repeat=5)), key=lambda p: (length(p), p))
idx = {p: i for i, p in enumerate(W)}
n = len(W)
L = np.array([length(p) for p in W], dtype=np.int16)
assert n == 3840 and L[0] == 0 and L[-1] == 25

def move(p, i, j, s):
    v = list(p)
    if i == j:
        v[i] = -v[i]
    else:
        v[i], v[j] = s*v[j], s*v[i]
    return tuple(v)

simples = [(0, 0, -1)] + [(i, i+1, 1) for i in range(4)]
roots = [(i, i, -1) for i in range(5)] + [
    (i, j, s) for i, j in combinations(range(5), 2) for s in (1, -1)
]
labels = [f"F{i+1}" if i == j else f"{'S' if s == 1 else 'N'}{i+1}{j+1}"
          for i, j, s in roots]
T = [move(W[0], *r) for r in roots]
R = np.array([[idx[move(p, *r)] for r in simples] for p in W], dtype=np.int32)
N = np.array([[idx[tuple(t[k-1] if k > 0 else -t[-k-1] for k in p)]
               for t in T] for p in W], dtype=np.int32)
D = (L[R] < L[:, None]) @ (1 << np.arange(5))
assert len(set(T)) == 25 and np.all((L[N] < L[:, None]).sum(axis=1) == L)
assert np.all(N[N, np.arange(25)] == np.arange(n)[:, None])

def pack(row):
    return int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")

I = np.zeros((n, n), dtype=bool)
bits = []
Q = np.empty((n, n), dtype=np.int8)
for w in range(n):
    if w == 0:
        I[w, 0] = True
    else:
        s = int(np.flatnonzero(L[R[w]] < L[w])[0])
        u = R[w, s]
        I[w] = I[u] | I[u, R[:, s]]
    b = 1 << w
    for v in N[w, L[N[w]] == L[w]-1]:
        b |= bits[v]
    assert b == pack(I[w])
    bits.append(b)
    deg = I[w, N].sum(axis=1)
    Q[w] = np.where(I[w], deg - L[w], -100)
    assert Q[w, w] == 0 and np.all(Q[w, I[w]] >= 0)
assert I[-1].all()

counts = Counter()
classes = Counter()
levels = Counter()
starts = Counter()
detectors = Counter()
best = {}
level_example = {}

for w in range(n):
    positive = pack(Q[w] > 0)
    if not positive:
        counts["no positive"] += 1
        continue
    a = positive.bit_length()-1
    if positive & ~bits[a]:
        counts["multiple maximal positives"] += 1
        continue
    counts["unique maximal positive"] += 1
    ia = I[a]
    J = int(D[w])
    assert (D[a] & J) == J
    c = int(Q[w, a])
    m = int(Q[a, ia].max())
    ok = bool(np.all(Q[w, ia] + Q[a, ia] == c))
    classes[ok, m > 0] += 1
    if not m:
        continue
    levels[ok, c, m] += 1
    level_example.setdefault((ok, c, m), (W[w], W[a]))
    at_level = ia & (Q[a] == c)
    eligible_rep = (D & J) == J
    xs = np.flatnonzero(at_level & eligible_rep)
    assert bool(xs.size) == bool(at_level.any())
    starts[ok, "tops attaining c" if xs.size else "tops not attaining c"] += 1
    starts[ok, "all vertices attaining c"] += int(at_level.sum())
    starts[ok, "max reps attaining c"] += len(xs)
    for x in xs:
        vs = N[x]
        up = I[w, vs] & (L[vs] > L[x])
        eligible = up & eligible_rep[vs]
        detect = eligible & (Q[w, vs] > 0)
        if ok:
            assert Q[w, x] == 0
            assert np.array_equal(detect, eligible & I[a, vs] & (Q[a, vs] < c))
        if Q[w, x] != 0:
            continue
        nd = int(detect.sum())
        starts[ok, "zero starts at c"] += 1
        detectors[ok, nd] += 1
        hidden = int((up & ~eligible & (Q[w, vs] > 0)).sum())
        cover = bool(np.any(detect & (L[vs] == L[x]+1)))
        simple = any(detect[roots.index(r)] for r in simples)
        starts[ok, "zero starts with hidden detectors"] += int(hidden > 0)
        starts[ok, "zero starts with a detecting cover"] += int(cover)
        starts[ok, "zero starts with a simple-left detector"] += int(simple)
        key = (ok, nd == 0)
        score = (nd, simple, -hidden, int(eligible.sum()), int(L[w]), w, int(x))
        if key not in best or score < best[key][0]:
            best[key] = (score, w, a, int(x), eligible.copy())

print("tops:", dict(counts))
print("unique tops by (identity holds, apex not rationally smooth):", dict(sorted(classes.items())))
print("nonsmooth-apex tops by (identity holds, c, max q_a):", dict(sorted(levels.items())))
print("start statistics for nonsmooth apices:", dict(sorted(starts.items())))
print("zero starts by (identity holds, number of eligible positive neighbors):", dict(sorted(detectors.items())))
print("example (w,a) per level class:", dict(sorted(level_example.items())))

def subword(lo, hi):
    word = []
    while hi:
        s = int(np.flatnonzero(L[R[hi]] < L[hi])[0])
        word.append(s)
        hi = R[hi, s]
    word.reverse()
    positions = []
    for j in reversed(range(len(word))):
        u = R[lo, word[j]]
        if L[u] < L[lo]:
            positions.append(j+1)
            lo = u
    assert lo == 0
    return word, positions[::-1]

for (ok, failure), (_, w, a, x, eligible) in sorted(best.items()):
    print("COUNTEREXAMPLE" if failure else "closest miss",
          "identity:", ok, "J:", [j for j in range(5) if D[w] & (1 << j)])
    for name, v in (("x", x), ("a", a), ("w", w)):
        present = [labels[j] for j in range(25) if I[w, N[v, j]]]
        print(name, W[v], "length", int(L[v]), "d_w", len(present), "left labels into I_w", present)
    print("x<=a, a<=w (upper reduced word, 1-based positions for lower):",
          subword(x, a), subword(a, w))
    print("all eligible upward (left label, window, length, full d_w, q_a or None):",
          [(labels[j], W[y], int(L[y]), int(L[w]+Q[w, y]),
            int(Q[a, y]) if I[a, y] else None)
           for j, y in enumerate(N[x]) if eligible[j]])
```
