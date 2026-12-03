```python
import numpy as np
from collections import Counter

# E8: 1-2-3-4-5-6-7 with 8 attached to 3.
A = 2 * np.eye(8, dtype=np.int32)
for i, j in [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (3, 8)]:
    A[i-1, j-1] = A[j-1, i-1] = -1

I = np.eye(8, dtype=np.int32)
roots = list(I.copy())
seen = set(map(tuple, roots))
for r in roots:
    for s, m in enumerate(A @ r):
        if m < 0:
            b = r - m * I[s]
            if tuple(b) not in seen:
                seen.add(tuple(b))
                roots.append(b)
R = np.array(sorted(seen, key=lambda b: (sum(b), b)), dtype=np.int32)
D = R @ A
assert len(R) == 120 and np.all(np.sum(R * D, axis=1) == 2)

def wordstr(word):
    return ''.join(str(s + 1) for s in word) or 'e'

def rootstr(r):
    return ''.join(map(str, R[r].tolist()))

def word_from_rho(g):
    g = g.copy()
    word = []
    while np.any(g < 0):
        s = int(np.flatnonzero(g < 0)[0])
        word.append(s)
        g -= g[s] * A[s]
    assert np.all(g == 1)
    return tuple(word)

def subword_positions(small_rho, big_word):
    g = small_rho.copy()
    positions = []
    for j, s in enumerate(big_word, 1):
        if g[s] < 0:
            positions.append(j)
            g -= g[s] * A[s]
    assert np.all(g == 1)
    return positions

def search(node, name, size, parabolic_length):
    # Index a maximal lift by p in W^J: the lift is w0*p, with w0=-Id.
    # G stores p*omega_node in Dynkin labels; F stores p*rho faithfully.
    G = [I[node-1].copy()]
    F = [np.ones(8, dtype=np.int32)]
    idx = {tuple(G[0]): 0}
    words, parents = [()], [None]
    for h, g in enumerate(G):
        for s in map(int, np.flatnonzero(g > 0)):
            v = g - g[s] * A[s]
            key = tuple(v)
            f = F[h] - F[h][s] * A[s]
            if key in idx:
                assert np.array_equal(F[idx[key]], f)
                continue
            idx[key] = len(G)
            G.append(v)
            F.append(f)
            words.append((s,) + words[h])
            parents.append((s, h))
    assert len(G) == size
    G, F = np.array(G), np.array(F)
    n = len(G)
    L = np.array(list(map(len, words)))
    assert np.array_equal(L, (F @ R.T < 0).sum(axis=1))
    assert max(L) == 120 - parabolic_length

    # below[h,b] iff b <= h among minimal lifts. Project every subword
    # of the fixed reduced word for h onto its weight-orbit endpoint.
    simple = np.empty((8, n), dtype=np.int32)
    for s in range(8):
        simple[s] = [idx[tuple(v)] for v in (G - G[:, s, None] * A[s]).tolist()]
    below = np.zeros((n, n), dtype=bool)
    below[0, 0] = True
    for h in range(1, n):
        s, j = parents[h]
        below[h] = below[j] | below[j, simple[s]]

    # target counts every reflection for defect. edge requires actual
    # minimal lifts to match and goes downward (upward for w0*p).
    target = np.empty((n, 120), dtype=np.int32)
    edge = np.zeros((n, 120), dtype=bool)
    for h in range(n):
        tg = G[h] - (R @ G[h])[:, None] * D
        js = target[h] = [idx[tuple(v)] for v in tg.tolist()]
        js = np.asarray(js)
        tf = F[h] - (R @ F[h])[:, None] * D
        exact = np.all(tf == F[js], axis=1)
        edge[h] = exact & (L[js] < L[h])
        assert (js == h).sum() == parabolic_length
        assert np.all(below[h, js[edge[h]]])
        # Independently check the subword ideal by its actual lower covers.
        covers = js[edge[h] & (L[js] == L[h]-1)]
        closure = below[covers].any(axis=0)
        closure[h] = True
        assert np.array_equal(closure, below[h])

    best = None
    print(name, "cosets", n, "positive roots", len(R), flush=True)
    for a in map(int, np.flatnonzero((L >= 1) & (L <= 4))):
        k = int(L[a])
        inside = below[:, a]
        misses = ~inside[target]
        q = k - misses.sum(axis=1)
        assert q[a] == 0 and np.all(q[inside] >= 0)
        positive = inside & (q > 0)
        zero = inside & (q == 0)
        exposed = zero & below[:, positive].any(axis=1)
        neighbor_count = (edge & positive[target]).sum(axis=1)
        bad = np.flatnonzero(exposed & (neighbor_count == 0))
        print("k", k, "w=w0*"+wordstr(words[a]),
              "included", int(inside.sum()),
              "defect_hist", sorted(Counter(q[inside].tolist()).items()),
              "zero_with_positive_above", int(exposed.sum()),
              "positive_neighbor_hist_for_these",
              sorted(Counter(neighbor_count[exposed].tolist()).items()),
              "counterexamples", len(bad), flush=True)
        for h in map(int, bad):
            eligible = np.flatnonzero(edge[h] & inside[target[h]])
            bs = np.flatnonzero(below[h] & positive)
            b = int(bs[np.argmax(L[bs])])
            key = (len(eligible), k, int(L[h] - L[b]), int(L[h]), h)
            if best is None or key < best[0]:
                best = (key, a, h, b, eligible, misses, q)

    if best is not None:
        _, a, h, b, eligible, misses, q = best
        print("CERTIFICATE", name, "omitted node", node,
              "root strings give coefficients in node order 1..8")
        for label, j in [('w', a), ('x', h), ('z', b)]:
            actual = word_from_rho(-F[j])
            assert len(actual) == 120 - L[j]
            print(label, "w0 times", wordstr(words[j]), "reduced", wordstr(actual),
                  "length", len(actual), "q", int(q[j]),
                  "miss_labels", [rootstr(r) for r in np.flatnonzero(misses[j])])
        print("positions for w0*w in w0*z:", subword_positions(F[a], words[b]))
        print("positions for w0*z in w0*x:", subword_positions(F[b], words[h]))
        print("ALL eligible upward neighbors: left root, w0 times word, q, miss_labels")
        for r in eligible:
            j = target[h, r]
            print(rootstr(r), wordstr(words[j]), int(q[j]),
                  [rootstr(t) for t in np.flatnonzero(misses[j])])

search(7, "E8/E7", 240, 63)
search(1, "E8/D7", 2160, 42)
```
