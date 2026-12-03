```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

X = np.array([[(w >> j) & 1 for j in range(6)] for w in range(64)], dtype=np.int64)
G = [tuple([j ^ g for j in range(4)] + [4 + (g >> 1), 5 - (g >> 1)]) for g in range(4)]

def wordmap(p):
    return [sum(int(X[w, p[j]]) << j for j in range(6)) for w in range(64)]

GW = [wordmap(p) for p in G]
seed = [min(f[w] for f in GW) for w in range(64)]
orbits = {s: [w for w in range(64) if seed[w] == s] for s in sorted(set(seed))}
omask = {s: sum(1 << w for w in ws) for s, ws in orbits.items()}

# Normalize the action, allowing either coordinate block to be complemented.
maps = set()
for p4 in permutations(range(4)):
    for tail in [(4, 5), (5, 4)]:
        p = p4 + tail
        if not all(any(all(p[g[j]] == h[p[j]] for j in range(6)) for h in G) for g in G):
            continue
        f = wordmap(p)
        for flip in (0, 15, 48, 63):
            maps.add(tuple(seed[f[w] ^ flip] for w in range(64)))
maps = sorted(maps)

def full(words):
    # Every 6x6 binary minor has absolute value <= 6^3 < 257.
    piv = {}
    for w in words:
        v = X[w].copy()
        for j in range(6):
            if v[j]:
                if j in piv:
                    v = (v - v[j] * piv[j]) % 257
                else:
                    piv[j] = v * pow(int(v[j]), -1, 257) % 257
                    break
        if len(piv) == 6:
            return True
    return False

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def maskof(ws):
    return sum(1 << int(w) for w in ws)

projections = []
cheap = []
for H in [(0, 1, 2, 3), (0, 1), (0, 2), (0, 3)]:
    blocks = sorted(set(tuple(sorted({G[g][i] for g in H})) for i in range(6)))
    Z = np.column_stack([X[:, b].sum(axis=1) for b in blocks])
    fixed = maskof(w for w in range(64) if all(GW[g][w] == w for g in H))
    projections.append((Z, fixed))
    for c in product((-1, 0, 1), repeat=len(blocks)):
        if any(c):
            z = Z @ c
            layers = [maskof(np.flatnonzero(z == k)) for k in sorted(set(z), reverse=True)]
            cheap.append((layers, fixed))

def cheap_pass(V):
    for layers, fixed in cheap:
        for layer in layers:
            f = V & layer
            if f:
                if not f & fixed and f.bit_count() >= 3:
                    return False
                break
    return True

def minor(A):
    if A.shape[1] == 1:
        return A[:, 0, 0]
    if A.shape[1] == 2:
        return A[:, 0, 0]*A[:, 1, 1] - A[:, 0, 1]*A[:, 1, 0]
    return np.einsum('ij,ij->i', A[:, 0], np.cross(A[:, 1], A[:, 2]))

def all_pass(V, words):
    # Each H-stable face is exposed by an H-invariant normal (average an
    # exposing normal), hence is the lift of a face of this projection.
    for Z, fixed in projections:
        pts, rev = np.unique(Z[words], axis=0, return_inverse=True)
        r = pts.shape[1]
        ids = np.array(list(combinations(range(len(pts)), r)), dtype=np.intp)
        A = pts[ids[:, 1:]] - pts[ids[:, :1]]
        N = np.column_stack([(-1)**j * minor(np.delete(A, j, axis=2)) for j in range(r)])
        offsets = -(N * pts[ids[:, 0]]).sum(axis=1)
        eq = np.column_stack((N, offsets))
        eq = eq[np.any(N != 0, axis=1)]
        eq //= np.gcd.reduce(np.abs(eq), axis=1)[:, None]
        first = np.argmax(eq != 0, axis=1)
        eq *= np.sign(eq[np.arange(len(eq)), first])[:, None]
        eq = np.unique(eq, axis=0)
        val = eq[:, :-1] @ pts.T + eq[:, -1:]
        supporting = val[(val.max(axis=1) == 0) | (val.min(axis=1) == 0)]
        facets = [maskof(w for w, v in zip(words, row[rev]) if v == 0) for row in supporting]
        seen, todo = {V}, [V]
        while todo:
            f = todo.pop()
            if not f & fixed:
                return False
            for facet in facets:
                q = f & facet
                # Three distinct cube vertices are never collinear.
                if q.bit_count() >= 3 and q not in seen:
                    seen.add(q)
                    todo.append(q)
    return True

seen = set()
passed = []
nfull, npass = Counter(), Counter()
for k in (3, 4, 5):
    for S in combinations(sorted(orbits)[1:], k):
        T = (0,) + S
        if T in seen:
            continue
        images = {tuple(sorted(f[w] for w in T)) for f in maps}
        images = {im for im in images if im[0] == 0}
        seen.update(images)
        V = sum(omask[s] for s in T)
        words = list(bits(V))
        if not full(words):
            continue
        nfull[k] += len(images)
        if cheap_pass(V) and all_pass(V, words):
            passed.append(T)
            npass[k] += len(images)
print("full by orbit count:", sorted(nfull.items()))
print("face-valid by orbit count:", sorted(npass.items()))
print("representatives:", len(passed))
print("nonzero orbit seeds:", [t[1:] for t in passed])
```
