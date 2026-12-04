```python
from itertools import product, combinations
from collections import Counter
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def build(masks):
    h = len(masks)
    A = [0] * (6 + h)
    def edge(u, v):
        A[u] |= 1 << v
        A[v] |= 1 << u
    for i in range(6):
        edge(i, (i + 1) % 6)
    for i, m in enumerate(masks):
        edge(6 + i, 6 + (i + 1) % h)
        for j in bits(m):
            edge(6 + i, j)
    return A

def has_p6(A):
    U = (1 << len(A)) - 1
    def extend(v, allowed, length):
        choices = A[v] & allowed
        if length == 5:
            return bool(choices)
        rest = allowed & ~A[v] & ~(1 << v)
        return any(extend(w, rest, length + 1) for w in bits(choices))
    return any(extend(v, U ^ (1 << v), 1) for v in range(len(A)))

def remainder(B, a, b, x):
    allowed = ((1 << len(B)) - 1) & ~(B[a] | B[b])
    seen = (1 << x) & allowed
    todo = seen
    while todo:
        v = (todo & -todo).bit_length() - 1
        todo &= todo - 1
        new = B[v] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

def guarded(B, R):
    W = [R & ~c for c in B]
    while True:
        reach = [0] * len(B)
        for d, s in enumerate(W):
            for r in bits(s):
                reach[d] |= B[r]
        V = W.copy()
        for c in range(len(B)):
            for d in bits(B[c]):
                V[c] &= reach[d]
        if V == W:
            return W
        W = V

def full(B, p, x=6):
    n = len(B)
    U = (1 << n) - 1
    expand = np.zeros(U + 1, dtype=np.uint16)
    for s in range(1, U + 1):
        expand[s] = int(expand[s & (s - 1)]) | B[(s & -s).bit_length() - 1]
    near = [list(bits(c)) for c in B]
    W = np.full((n,) * p, U, dtype=np.uint16)
    for axis in range(p):
        shape = [1] * p
        shape[axis] = n
        W &= np.array([U ^ c for c in B], dtype=np.uint16).reshape(shape)
    rounds = [int(np.count_nonzero(W))]
    while True:
        S = expand[W]
        for axis in range(p):
            T = np.moveaxis(S, axis, 0)
            S = np.moveaxis(np.stack([np.bitwise_and.reduce(T[m], axis=0)
                                      for m in near]), 0, axis)
        V = W & S
        if np.array_equal(V, W):
            return bool(np.all(W != 0)), rounds, (
                bool(int(W[0, 2, 4]) & (1 << x)) if p == 3 else None)
        W = V
        rounds.append(int(np.count_nonzero(W)))

def independent_path_count(A):
    count = 0
    for T in combinations(range(len(A)), 6):
        S = sum(1 << v for v in T)
        if sorted((A[v] & S).bit_count() for v in T) != [1, 1, 2, 2, 2, 2]:
            continue
        seen = 1 << T[0]
        for _ in range(5):
            for v in tuple(bits(seen)):
                seen |= A[v] & S
        count += seen == S
    return count

# First joint-witness branch: all three holes coincide, x lies on the hole,
# and the entire graph consists of this hole and the rooted C6.
# Each hole vertex misses all three even anchors; singleton odd masks
# already induce P6 with five cycle vertices. Identify hole reversal only.
alphabet = (0, 10, 34, 40, 42)
pairs = ((0, 2, 4), (0, 4, 2), (2, 4, 0))
for root in (34, 42):
    for h in (4, 5, 6):
        counts, profiles, copnums = Counter(), Counter(), Counter()
        first = None
        for tail in product(alphabet, repeat=h-1):
            if tail > tail[::-1]:
                continue
            masks = (root,) + tail
            counts["tested"] += 1
            A = build(masks)
            if has_p6(A):
                continue
            counts["P6-free"] += 1
            B = [s | (1 << v) for v, s in enumerate(A)]
            Rs = [remainder(B, a, b, 6) for a, b, _ in pairs]
            H = ((1 << h) - 1) << 6
            assert Rs == [H] * 3
            if any(H & ~c == 0 for c in B):
                continue
            counts["undominated"] += 1
            W = guarded(B, H)
            profile = tuple(int(bool(W[c] & 64)) for _, _, c in pairs)
            profiles[profile] += 1
            if profile != (1, 1, 1):
                continue
            counts["all-three"] += 1
            outcomes = {p: full(B, p) for p in (1, 2, 3)}
            c = next((p for p in (1, 2, 3) if not outcomes[p][0]), ">=4")
            copnums[c] += 1
            if first is None or c == ">=4":
                first = dict(masks=masks, six_subsets_with_P6=independent_path_count(A),
                             R=H, guarded_fixed_point=W, unrestricted=outcomes)
        print("root", root, "hole", h, dict(counts), "guard_profiles", dict(profiles),
              "cop_numbers", dict(copnums), "witness", first, flush=True)
```
