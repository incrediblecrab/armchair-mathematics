```python
from itertools import combinations
from collections import Counter, defaultdict
import numpy as np

I = tuple(range(1, 8))
A = I + tuple(-i for i in reversed(I))
rank = {a: i for i, a in enumerate(A, 1)}

def length(z):
    return sum(a < 0 for a in z) + sum(
        int(rank[a] > rank[b]) + int(rank[a] > rank[-b])
        for a, b in combinations(z, 2)
    )

P = []
for a, b in combinations(A, 2):
    if abs(a) == abs(b):
        continue
    for c in A:
        used = {abs(a), abs(b), abs(c)}
        if len(used) == 3:
            P.append((a, b, c) + tuple(i for i in I if i not in used))
P.sort(key=lambda z: (length(z), tuple(rank[a] for a in z)))
idx = {z: i for i, z in enumerate(P)}
flag = {z[:3]: i for i, z in enumerate(P)}
L = np.array(list(map(length, P)))
n = len(P)
assert n == len(idx) == len(flag) == 840 and L[-1] == 49 - 17

# F_i negates i; D_ij exchanges i,j; P_ij exchanges i,-j and j,-i.
labels, maps = [], []
def add(label, changes):
    m = {i: changes.get(i, i) for i in I}
    labels.append(label)
    maps.append(m | {-i: -m[i] for i in I})

for i in I:
    add(("F", i), {i: -i})
for i, j in combinations(I, 2):
    add(("D", i, j), {i: j, j: i})
    add(("P", i, j), {i: -j, j: -i})
simple = [labels.index(("D", i, i+1)) for i in range(1, 7)] + [labels.index(("F", 7))]
raw = [[tuple(m[a] for a in z) for m in maps] for z in P]
actual = np.array([[idx.get(y, -1) for y in row] for row in raw])
proj = np.array([[flag[(*sorted(y[:2], key=rank.get), y[2])] for y in row] for row in raw])
rawlen = np.array([[length(y) for y in row] for row in raw])
down = rawlen < L[:, None]
assert len(maps) == 49 and np.all((proj == np.arange(n)[:, None]).sum(axis=1) == 17)
assert np.all(down.sum(axis=1) == L)

# Minimal representatives below j, by the reduced-subword criterion.
# If a reduced subword starts with s and represents a minimum, its suffix is a minimum.
le = np.eye(n, dtype=bool)
for j in range(1, n):
    s, k = next((s, k) for s in simple if (k := actual[j, s]) >= 0 and L[k] == L[j]-1)
    sub = np.flatnonzero(le[:, k])
    le[sub, j] = True
    images = actual[sub, s]
    le[images[images >= 0], j] = True

# Independent full signed-permutation Bruhat test: compare every sorted prefix
# in the embedding with alphabet 1,...,7,-7,...,-1.
def signature(z):
    half = tuple(rank[a] for a in z)
    full = half + tuple(15-a for a in reversed(half))
    return [a for k in range(1, 15) for a in sorted(full[:k])]

sig = np.array([signature(z) for z in P], dtype=np.int8)
rawsig = np.array([[signature(y) for y in row] for row in raw], dtype=np.int8)
for j in range(n):
    assert np.array_equal(le[:, j], np.all(sig <= sig[j], axis=1))

stats = defaultdict(Counter)
hist = Counter()
best = {}
for v in np.flatnonzero((L >= 2) & (L <= 6)):
    k = int(L[v])
    good = le[v]
    allowed = good[proj]
    assert np.array_equal(allowed, np.all(rawsig >= sig[v], axis=2))
    h = (~allowed).sum(axis=1)
    q = k - h
    assert q[v] == 0 and np.all(q[good] >= 0)
    pos = good & (q > 0)
    zero = good & (q == 0)
    signal = zero & le[pos].any(axis=0)
    edge = down & allowed & (actual >= 0)
    rawpos = down & allowed & (q[proj] > 0)
    ep = edge & rawpos
    lost = rawpos & (actual < 0)
    cnt = ep.sum(axis=1)
    simplepos = ep[:, simple].any(axis=1)
    coverpos = (ep & (rawlen == L[:, None]-1)).any(axis=1)
    st = stats[k]
    st.update(tops=1, pairs=int(good.sum()), zero=int(zero.sum()), signal=int(signal.sum()),
              lost_positive=int((signal & lost.any(axis=1)).sum()),
              no_simple=int((signal & ~simplepos).sum()), no_cover=int((signal & ~coverpos).sum()),
              one_eligible_positive=int((signal & (cnt == 1)).sum()),
              failures=int((signal & (cnt == 0)).sum()))
    hist.update(map(int, cnt[signal]))
    for u in np.flatnonzero(signal):
        kind = "counterexample" if cnt[u] == 0 else "rescued"
        score = (bool(simplepos[u]), not bool(lost[u].any()), int(cnt[u]),
                 int(edge[u].sum()), k, int(L[u]), int(u))
        if kind in best and best[kind][0] <= score:
            continue
        p = max(np.flatnonzero(pos & le[:, u]), key=lambda j: L[j])
        def record(j):
            return dict(z=P[j], length=int(L[j]), h=int(h[j]), degree=int(49-h[j]),
                        missing=[labels[r] for r in np.flatnonzero(~allowed[j])])
        best[kind] = (score, dict(v=P[v], top_length=49-k, u=record(u), p=record(p),
            eligible=[(labels[r], record(actual[u, r])) for r in np.flatnonzero(edge[u])],
            ineligible_positive=[(labels[r], raw[u][r], P[proj[u,r]], int(q[proj[u,r]]))
                                 for r in np.flatnonzero(lost[u])]))

for k in sorted(stats):
    print("depth", k, dict(stats[k]))
print("total", dict(sum(stats.values(), Counter())))
print("positive eligible neighbor histogram among signals", sorted(hist.items()))
for kind, (_, example) in best.items():
    print(kind, example)
```
