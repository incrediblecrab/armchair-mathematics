```python
from collections import Counter
from math import gcd
import base64
import zlib
import numpy as np

# Exhaust all connected circulants of orders 19..30 that are P6-free.
# Multiplication by a unit is used only to skip provably isomorphic parameters.
def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def has_pentagon(A):
    # Translation puts a vertex of any induced pentagon at 0.
    closed = [v | (1 << i) for i, v in enumerate(A)]
    for a in bits(A[0]):
        for b in bits(A[a] & ~closed[0]):
            for c in bits(A[b] & ~(closed[0] | closed[a])):
                if A[c] & A[0] & ~(closed[a] | closed[b]):
                    return True
    return False

def path_table(A):
    # Count oriented induced paths starting at 0. Reject upon finding a P6.
    counts = [0] * 7
    def visit(v, blocked, length):
        counts[length] += 1
        if length == 6:
            return False
        for w in bits(A[v] & ~blocked):
            if not visit(w, blocked | A[v], length + 1):
                return False
        return True
    if not visit(0, 1, 1):
        return None
    n = len(A)
    return [n] + [n * counts[j] // 2 for j in range(2, 7)]

def game(n, steps, h):
    # Fix the robber at 0 by translation: x_i = cop_i - robber mod n.
    # A robber move translates ALL coordinates by the same amount.
    shape = (n,) * h
    axes = tuple(range(h))
    collision = np.zeros(shape, dtype=bool)
    for i in axes:
        sl = [slice(None)] * h
        sl[i] = 0
        collision[tuple(sl)] = True
    W = collision.copy()  # cops to move
    rank = 0
    while True:
        R = W.copy()  # robber pass
        for d in steps:
            R &= np.roll(W, (d,) * h, axis=axes)
        R |= collision
        T = R
        for i in axes:  # each cop moves once; robber stays frozen
            V = T.copy()  # cop pass
            for d in steps:
                V |= np.roll(T, d, axis=i)
            T = V
        T |= collision
        if np.array_equal(T, W):
            break
        rank += 1
        W = T
        if W.all():
            return rank, n ** h, None
    # For each ordered cop placement, intersect over EVERY robber start.
    starts = W.copy()
    for r in range(1, n):
        starts &= np.roll(W, (r,) * h, axis=axes)
    return rank, int(starts.sum()), (W, R)

assert game(5, (1, 4), 1)[1] == 0
assert game(5, (1, 4), 2)[1] == 25

hist = Counter()
weighted = Counter()
hardest = {}
for n in range(19, 31):
    m = n // 2
    perms = []
    for u in range(1, n):
        if gcd(n, u) == 1:
            p = tuple(1 << (min((u*j) % n, (-u*j) % n) - 1)
                      for j in range(1, m + 1))
            if p not in perms:
                perms.append(p)
    seen = set()
    tally = Counter()
    for mask in range(1 << m):
        if mask in seen:
            continue
        idx = tuple(bits(mask))
        orbit = {sum(p[j] for j in idx) for p in perms}
        seen.update(orbit)
        S = tuple(j + 1 for j in idx)
        tally["unit_orbits"] += 1
        if gcd(n, *S) != 1:
            continue
        tally["connected"] += 1
        if gcd(n, *(j for j in range(1, m + 1) if j not in S)) != 1:
            continue  # disconnected complement: nontrivial complete join
        tally["nonjoin"] += 1
        steps = tuple(sorted(set(S) | {n-d for d in S}))
        A = [sum(1 << ((v+d) % n) for d in steps) for v in range(n)]
        if not has_pentagon(A):
            continue  # includes the bipartite and chordal exclusions
        tally["induced_C5"] += 1
        paths = path_table(A)
        if paths is None:
            continue
        L = max(i for i, count in enumerate(paths, 1) if count)
        k = max(5, L + 1)
        assert paths[k-1] == 0
        h = k - 3
        rank, winning_placements, cert = game(n, steps, h)
        key = (k, rank, winning_placements == 0)
        hist[key] += 1
        weighted[key] += len(orbit)
        tally[f"tested_k{k}"] += 1
        if k not in hardest or rank > hardest[k][0]:
            hardest[k] = (rank, n, S, paths, winning_placements)
        if winning_placements == 0:
            print("HIT: n, connection distances, k, counts(P1..P6):",
                  n, S, k, paths)
            # Unmarked cops-to-move and robber-to-move tables, respectively.
            # C-order indexed by relative cop positions, bit 0 packed first.
            for phase, table in zip(("cop", "robber"), cert):
                raw = np.packbits(~table, bitorder="little").tobytes()
                print(phase, base64.b64encode(zlib.compress(raw)).decode())
            raise SystemExit
    assert len(seen) == 1 << m
    print(n, dict(tally), flush=True)
print("Histogram (k, fixed-point cop rounds, hit): unit-orbits / raw parameters")
for key in sorted(hist):
    print(key, hist[key], weighted[key])
print("Largest rank per k: (rank,n,S,counts of induced P1..P6,winning ordered placements)")
for k in sorted(hardest):
    print(k, hardest[k])
```
