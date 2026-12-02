```python
from collections import Counter
import numpy as np

E = np.eye(8, dtype=np.int32)
A = 2 * E
for i, j in [(1,3), (3,4), (2,4), (4,5), (5,6), (6,7), (7,8)]:
    A[i-1, j-1] = A[j-1, i-1] = -1
J = [0, 1, 2, 3, 4, 5, 7]
rho = np.ones(8, dtype=np.int32)

# Positive roots in simple-root coordinates; weights below are in Dynkin labels.
roots = list(E.copy())
seen = {b.tobytes() for b in roots}
for b in roots:
    c = b @ A
    for i in np.flatnonzero(c < 0):
        v = b.copy()
        v[i] -= c[i]
        if v.tobytes() not in seen:
            seen.add(v.tobytes())
            roots.append(v)
B = np.array(sorted(roots, key=lambda b: (int(b.sum()), tuple(b))))
BA = B @ A
simple = B.sum(axis=1) == 1
assert len(B) == 120

# BFS gives a reduced word for the minimal lift a_p, and H[p] = a_p rho.
P, H = [E[6].copy()], [rho.copy()]
ids = {P[0].tobytes(): 0}
rank, parent = [0], [None]
for k, p in enumerate(P):
    for i in np.flatnonzero(p > 0):
        v = p - p[i]*A[i]
        key = v.tobytes()
        if key not in ids:
            ids[key] = len(P)
            P.append(v)
            H.append(H[k] - H[k][i]*A[i])
            rank.append(rank[k]+1)
            parent.append((int(i), k))
P, H = np.array(P), np.array(H)
n = len(P)
assert (n, max(rank)) == (6720, 83)
bit = [1 << k for k in range(n)]

def mask(indices):
    m = 0
    for k in indices:
        m |= bit[k]
    return m

D, adj, up, maximal, cover, simp = [], [], [], [], [], []
ranks = np.asarray(rank)
for k, p in enumerate(P):
    pairing = B @ p
    moved = p - pairing[:, None]*BA
    dest = np.array([ids[row.tobytes()] for row in moved])
    neg, pos = pairing < 0, pairing > 0
    assert np.count_nonzero(pairing == 0) == 37
    assert neg.sum() == rank[k] and np.all(ranks[dest[pos]] > rank[k])
    assert len(set(dest[pairing != 0].tolist())) == 83
    d = bit[k]
    for j in dest[neg]:
        d |= D[j]
    D.append(d)
    adj.append(mask(dest[pairing != 0]))
    up.append(mask(dest[pos]))
    # s_alpha x_p = x_q iff s_alpha a_p = a_q, tested on regular rho.
    reflected = H[k] - (B @ H[k])[:, None]*BA
    ok = pos & (reflected == H[dest]).all(axis=1)
    maximal.append(mask(dest[ok]))
    cover.append(mask(dest[ok & (ranks[dest] == rank[k]+1)]))
    simp.append(mask(dest[ok & simple]))
assert D[-1].bit_count() == n

def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def members(m):
    a = np.frombuffer(m.to_bytes((n+7)//8, "little"), dtype=np.uint8)
    return np.flatnonzero(np.unpackbits(a, bitorder="little")).tolist()

stats, by_codim, detector_hist = Counter(), Counter(), Counter()
samples = {}
def sample(category, key, data):
    if category not in samples or key < samples[category][0]:
        samples[category] = (key, data)

for u, d in enumerate(D):
    posset = below_positive = 0
    inside = members(d)
    for k in inside:
        q = (adj[k] & d).bit_count() - rank[u]
        assert q >= 0
        if q:
            posset |= bit[k]
            below_positive |= D[k]
    assert not (posset & bit[u])
    zero = d ^ posset
    eligible = zero & below_positive
    stats["tops"] += 1
    stats["comparable"] += len(inside)
    stats["zero"] += zero.bit_count()
    if eligible:
        stats["eligible_tops"] += 1
    for k in indices(eligible):
        det = maximal[k] & posset
        raw = (up[k] & posset).bit_count()
        nm, nc = det.bit_count(), (cover[k] & posset).bit_count()
        ns = (simp[k] & posset).bit_count()
        stats["eligible"] += 1
        stats["no_detector"] += not nm
        stats["no_detecting_cover"] += not nc
        stats["noncover_only"] += bool(nm and not nc)
        stats["no_detecting_simple"] += not ns
        stats["sole_detector"] += nm == 1
        stats["positive_moves_before_filter"] += raw
        stats["positive_moves_after_filter"] += nm
        by_codim[83-rank[u]] += 1
        detector_hist[nm] += 1
        data = (k, u, raw, nm, nc)
        if not nm:
            sample("counterexample", (rank[u], rank[k], k, u), data)
        elif not nc:
            sample("noncover_only", (rank[u], rank[k], k, u), data)
        else:
            sample("near_miss", (nm != 1, ns != 0, -(raw-nm), rank[u], k, u), data)

print("TOTALS", dict(stats))
print("ELIGIBLE_BY_TOP_CODIMENSION", sorted(by_codim.items()))
print("MAXIMAL_DETECTOR_MULTIPLICITY", sorted(detector_hist.items()))

# Independent certificate: full group elements are regular chambers g rho.
# Greedy subword membership uses a reduced word for w, not the quotient closure.
jsteps, h = [], rho.copy()
while any(h[i] > 0 for i in J):
    i = next(i for i in J if h[i] > 0)
    h = h - h[i]*A[i]
    jsteps.append(i)
wJ = jsteps[::-1]
assert len(wJ) == 37

def word(k):
    prefix = []
    while parent[k] is not None:
        i, k = parent[k]
        prefix.append(i)
    return prefix + wJ

def chamber(word):
    h = rho.copy()
    for i in reversed(word):
        h = h - h[i]*A[i]
    return h

def in_interval(chambers, topword):
    v = chambers.copy()
    for i in topword:
        t = np.minimum(v[:, i], 0)
        v -= t[:, None]*A[i]
    return (v == rho).all(axis=1)

def reflections(h):
    return h - (B @ h)[:, None]*BA

def degree(h, topword):
    return int(in_interval(reflections(h), topword).sum())

def digits(seq):
    return ''.join(str(i+1) for i in seq)

for category, (_, (k, u, raw, nm, nc)) in samples.items():
    X, W = word(k), word(u)
    cx = chamber(X)
    assert len(W) == int((B @ chamber(W) < 0).sum())
    assert len(X) == int((B @ cx < 0).sum())
    assert in_interval(cx[None, :], W)[0]
    dx = degree(cx, W)
    assert dx == len(W)

    # Images of all simple roots under x, stored by row.
    xi = E.copy()
    for i in reversed(X):
        xi[:, i] -= xi @ A[:, i]
    assert (xi[J] <= 0).all()
    ys = reflections(cx)
    inside = in_interval(ys, W)
    upward = (B @ cx) > 0
    neighbors, rawpos = [], []
    for a in np.flatnonzero(inside & upward):
        dy = degree(ys[a], W)
        if dy > len(W):
            rawpos.append(''.join(map(str, B[a].tolist())))
        yJ = xi[J] - (xi[J] @ BA[a])[:, None]*B[a]
        if (yJ <= 0).all():
            gap = int((B @ ys[a] < 0).sum()) - len(X)
            neighbors.append((''.join(map(str, B[a].tolist())), gap, dy))
    assert len(rawpos) == raw
    assert sum(dy > len(W) for _, _, dy in neighbors) == nm
    assert sum(gap == 1 and dy > len(W) for _, gap, dy in neighbors) == nc

    z = next(j for j in members(D[u])
             if D[j] & bit[k] and (adj[j] & D[u]).bit_count() > rank[u])
    Z = word(z)
    cz = chamber(Z)
    assert in_interval(cx[None, :], Z)[0] and in_interval(cz[None, :], W)[0]
    dz = degree(cz, W)
    assert dz > len(W)
    print("CERTIFICATE", category, "x,w,z =", digits(X), digits(W), digits(Z))
    print("lengths(x,w,z) =", (len(X), len(W), len(Z)), "degrees(x,z) =", (dx, dz))
    print("all positive upward labels before maximality (simple-root coefficients):", rawpos)
    print("all upward maximal neighbors (label,length gap,degree):", neighbors)
```
