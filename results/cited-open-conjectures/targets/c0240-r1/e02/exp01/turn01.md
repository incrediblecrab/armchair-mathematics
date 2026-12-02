```python
from collections import Counter
from functools import lru_cache
from math import gcd
from time import monotonic

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

def points(x):
    return [b.bit_length() - 1 for b in bits(x)]

def submasks(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y - 1) & x

@lru_cache(None)
def layers(s):
    groups = [[] for _ in range(s + 1)]
    for x in range(1 << s):
        groups[x.bit_count()].append(x)
    pos = {x: j for group in groups for j, x in enumerate(group)}
    return [len(group) for group in groups], pos

def compress(x, base):
    return sum(1 << j for j, b in enumerate(bits(base)) if x & b)

def rank_matching(U, V, others):
    A, C, I = U & ~V, V & ~U, U & V
    s = A.bit_count()
    sizes, pos = layers(s)
    forbidden = {}
    # Pair U with V. For every other left vertex U|X, pair it with
    # V|(A\D), where |D|=|X|. Their intersection has exactly |U| points,
    # so it is compatible iff it EQUALS one of the translates.
    for T in others:
        if I & ~T:
            continue
        X, D = compress(T & C, C), compress(U & ~T, A)
        k = X.bit_count()
        assert 0 < k < s and k == D.bit_count()
        offset = (pos[D] - pos[X]) % sizes[k]
        forbidden.setdefault(k, set()).add(offset)
    # Any unused cyclic offset explicitly matches an entire rank.
    return all(len(offsets) < sizes[k] for k, offsets in forbidden.items())

def full_matching(n, U, h, V, others, shifts):
    K = U | V
    L = [U | x for x in submasks(V & ~U) if (U | x) != K]
    R = [V | y for y in submasks(U & ~V) if (V | y) != K]
    la, ra = np.array(L, dtype=np.uint64), np.array(R, dtype=np.uint64)
    m = len(L)
    conflict = np.ones((m, m), dtype=bool)
    for T in others:
        conflict[np.ix_((la & T) == T, (ra & T) == T)] = False
    mate = maximum_bipartite_matching(csr_matrix(conflict), perm_type="column")
    used = [(i, int(j)) for i, j in enumerate(mate) if j >= 0]
    assert len({j for i, j in used}) == len(used)
    assert all(conflict[i, j] for i, j in used)
    if len(used) == m:
        return True

    inverse = {j: i for i, j in used}
    H = {i for i in range(m) if mate[i] < 0}
    todo, N = list(H), set()
    while todo:
        i = todo.pop()
        for j0 in np.flatnonzero(conflict[i]):
            j = int(j0)
            if j not in N:
                N.add(j)
                assert j in inverse
                if inverse[j] not in H:
                    H.add(inverse[j])
                    todo.append(inverse[j])
    assert N == set(np.flatnonzero(conflict[sorted(H)].any(axis=0)))
    assert len(H) - len(N) == m - len(used) > 0
    left = [L[i] for i in sorted(H)]
    kept = [R[j] for j in range(m) if j not in N]
    # Rectangles give witnessing shifts for every retained cross-pair.
    rects = []
    covered = [set() for _ in left]
    for T in others:
        rows = [i for i, x in enumerate(left) if not T & ~x]
        cols = [j for j, y in enumerate(kept) if not T & ~y]
        if rows and cols:
            rects.append((shifts[T], rows, cols))
            for i in rows:
                covered[i].update(cols)
    assert all(len(js) == len(kept) for js in covered)
    size = (1 + len(left) + len(kept)) << (n - K.bit_count())
    assert size > 1 << (n - U.bit_count())
    print("HALL CERTIFICATE; point i is bit 2**i",
          dict(n=n, B=points(U), h=h, K=points(K), H_masks=left,
               N_masks=[R[j] for j in sorted(N)], retained_right_masks=kept,
               witness_rectangles_shift_leftIndices_rightIndices=rects,
               matching=len(used), side=m, size=size, star=1 << (n-U.bit_count())),
          flush=True)
    return False

def search(n, deadline):
    mask = (1 << n) - 1
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    images = {u: [1 << ((u*i) % n) for i in range(n)] for u in units}
    def rot(x, h):
        return ((x << h) & mask) | (x >> (n-h))
    seen = bytearray(1 << n)
    counts, hist = Counter(), Counter()
    example = None
    for U in range(1, mask):
        if seen[U]:
            continue
        if monotonic() > deadline:
            return "partial before B-mask " + str(U), counts, hist, example
        p = points(U)
        orbit = [rot(U, h) for h in range(n)]
        shifts = {T: h for h, T in reversed(list(enumerate(orbit)))}
        stab = []
        for u in units:
            T = sum(images[u][i] for i in p)
            if T in shifts:
                stab.append(u)
            for h in range(n):
                seen[rot(T, h)] = 1
        counts["B_classes"] += 1
        for h in range(1, n):
            V = orbit[h]
            if U == V or any((u*h) % n < h for u in stab):
                continue
            s = (V & ~U).bit_count()
            if n > 18 and s > 8:
                continue
            counts["pair_classes"] += 1
            K = U | V
            others = [T for T in shifts if T != U and T != V and not T & ~K]
            if not others:
                counts["complete_bipartite"] += 1
                continue
            hist[s] += 1
            if rank_matching(U, V, others):
                counts["explicit_rank_perfect"] += 1
            else:
                if example is None:
                    example = (points(U), h, s, len(others))
                if not full_matching(n, U, h, V, others, shifts):
                    return "FOUND", counts, hist, example
                counts["full_graph_perfect"] += 1
    return "complete", counts, hist, example

deadline = monotonic() + 255
total = Counter()
for n in range(2, 24):
    status, c, hist, example = search(n, deadline)
    total.update(c)
    print(n, status, dict(c), "third-translate cores by s", sorted(hist.items()),
          "first full-graph fallback (B,h,s,#third)", example, flush=True)
    if status != "complete":
        break
print("TOTAL", dict(total), flush=True)
```
