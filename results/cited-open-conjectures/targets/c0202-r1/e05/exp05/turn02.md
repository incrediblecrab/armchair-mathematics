```python
import hashlib
from functools import lru_cache
import numpy as np

def gray(t):
    return t ^ (t >> 1)

def rank(w):
    t = w ^ (w >> 1)
    for s in (2, 4, 8, 16, 32):
        t = t ^ (t >> s)
    return t

def rot(w, n):
    return ((w << 1) & ((1 << n) - 1)) | (w >> (n - 1))

@lru_cache(None)
def root_ranks(m):
    seen = bytearray(1 << m)
    ranks = []
    for w in range(1, (1 << m) - 1):
        if seen[w]:
            continue
        v, orbit = w, []
        while not seen[v]:
            seen[v] = 1
            orbit.append(rank(v))
            v = rot(v, m)
        assert v == w and len(orbit) == m
        ranks.append(min(orbit))
    return np.array(sorted(ranks), dtype=np.int64)

def canonical(t, n):
    # Rotate the displayed word itself and independently invert the BRGC.
    idx = np.arange(len(t))
    w = gray(t)
    for _ in range(1, n):
        if not len(idx):
            break
        w = rot(w, n)
        keep = rank(w) >= t[idx]
        idx, w = idx[keep], w[keep]
    ok = np.zeros(len(t), dtype=bool)
    ok[idx] = True
    return ok

def failure_certificate(a, c, n):
    x, y = int(gray(a)), int(gray(c))
    sx = format(x, f"0{n}b")
    p = next(p for p in range(1, n + 1)
             if n % p == 0 and sx[:p] * (n // p) == sx)
    v, distances = y, []
    for _ in range(n):
        distances.append((x ^ v).bit_count())
        v = rot(v, n)
    return dict(ranks=(a, c), words=(sx, format(y, f"0{n}b")),
                predecessor_root=sx[:p], exponent=n//p,
                exempt=p < n and sx[:p].count("1") % 2 == 1,
                displayed_distance=distances[0], graph_distance=min(distances),
                open_gap_checked=c-a-1)

profiles = {}
for m, k, side in [(19, 2, -1), (19, 2, 1), (13, 3, 1),
                   (17, 3, 1), (19, 3, 1)]:
    n = m * k
    r = root_ranks(m)
    r = r[(r & 1) == int(side < 0)]
    assert len(r) == ((1 << (m - 1)) - 1) // m
    multiplier = ((1 << n) - 1) // ((1 << m) - 1)
    b = rank(gray(r) * multiplier)
    assert canonical(b, n).all()
    if side < 0:
        assert np.array_equal(b, (r + 1) * ((1 << m) - 1))

    bound = np.full(len(r), -1, dtype=np.int64)
    for i in range(1, n + 1):
        t = b ^ ((1 << i) - 1)
        ix = np.flatnonzero((bound == -1) & ((t - b) * side > 0))
        ix = ix[canonical(t[ix], n)]
        # On a fixed side, the highest changed bit orders candidates by distance.
        bound[ix] = t[ix]
    missing = bound == -1
    bound[missing] = 0 if side < 0 else rank((1 << n) - 1)
    assert canonical(bound, n).all()
    lengths = (bound - b) * side - 1
    assert (lengths >= 0).all()

    actual = bound.copy()
    interior_minima = 0
    tested = 0
    for lo in range(0, len(r), 256):
        hi = min(lo + 256, len(r))
        L = lengths[lo:hi]
        owner = np.repeat(np.arange(lo, hi), L)
        offset = 1 + np.arange(len(owner)) - np.repeat(L.cumsum() - L, L)
        t = b[owner] + side * offset
        good = np.flatnonzero(canonical(t, n))
        tested += len(t)
        interior_minima += len(good)
        if len(good):
            ix, first = np.unique(owner[good], return_index=True)
            actual[ix] = t[good[first]]
    assert tested == int(lengths.sum())
    assert canonical(actual, n).all()
    diff = gray(b) ^ gray(actual)
    assert (diff != 0).all()
    bad = np.flatnonzero((diff & (diff - 1)) != 0)
    gap = (actual - b) * side
    j = int(np.argmax(gap))
    pairs = np.column_stack((r, b, actual)).astype("<u8")
    print(dict(m=m, k=k, side=side, anchors=len(r), no_bound=int(missing.sum()),
               interior_ranks_checked=tested, interior_minima=interior_minima,
               closer_than_bound=int((actual != bound).sum()),
               displayed_failures=len(bad), unit=int((gap == 1).sum()),
               max_gap=int(gap[j]), largest_example_root_anchor_neighbor=pairs[j].tolist(),
               sorted_triples_sha256=hashlib.sha256(pairs.tobytes()).hexdigest()),
          flush=True)
    for j in bad[:3]:
        a, c = sorted((int(b[j]), int(actual[j])))
        print(failure_certificate(a, c, n), flush=True)
    if m == 19 and side > 0:
        profiles[k] = np.column_stack((r, gap))

print("identical_outgoing_gap_for_each_19_bit_root_at_k_2_and_3",
      np.array_equal(profiles[2], profiles[3]))
```
