```python
from itertools import combinations
from collections import Counter
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def append(A, mask):
    n = len(A)
    return [s | (((mask >> i) & 1) << n) for i, s in enumerate(A)] + [mask]

def path6(A):
    U = (1 << len(A)) - 1
    def dfs(v, allowed, depth):
        nxt = A[v] & allowed
        if depth == 5:
            return bool(nxt)
        rest = allowed & ~A[v] & ~(1 << v)
        return any(dfs(w, rest, depth + 1) for w in bits(nxt))
    return any(dfs(v, U ^ (1 << v), 1) for v in range(len(A)))

def component(B, a, b):
    allowed = ((1 << len(B)) - 1) & ~(B[a] | B[b])
    seen = 1 << 6
    assert seen & allowed
    todo = seen
    while todo:
        t = todo & -todo
        new = B[t.bit_length()-1] & allowed & ~seen
        todo = (todo ^ t) | new
        seen |= new
    return seen

def guarded(B, R):
    W = [R & ~s for s in B]
    while True:
        reach = []
        for m in W:
            s = 0
            for r in bits(m):
                s |= B[r]
            reach.append(s)
        V = W.copy()
        for c, m in enumerate(B):
            for d in bits(m):
                V[c] &= reach[d]
        if W == V:
            return W
        W = V

def unrestricted(B, p, expand):
    n = len(B)
    U = (1 << n) - 1
    W = np.full((n,) * p, U, dtype=np.uint16)
    near = [list(bits(m)) for m in B]
    for axis in range(p):
        shape = [1] * p
        shape[axis] = n
        W &= np.array([U ^ m for m in B], dtype=np.uint16).reshape(shape)
    counts = [int(np.count_nonzero(W))]
    while True:
        S = expand[W]
        for axis in range(p):
            F = np.moveaxis(S, axis, 0)
            S = np.moveaxis(np.stack([np.bitwise_and.reduce(F[vs], axis=0)
                                      for vs in near]), 0, axis)
        V = W & S
        if np.array_equal(V, W):
            return bool(np.all(W)), counts, (
                bool(int(W[0, 2, 4]) & 64) if p == 3 else None)
        W = V
        counts.append(int(np.count_nonzero(W)))

# Strengthen the all-three witness by requiring the previously identified
# necessary gateway diversity. The three guard pairs can still use the same
# induced hole 6-7-8-9-6; compute their actual components, not just this hole.
A = [(1 << ((i+1) % 6)) | (1 << ((i-1) % 6)) for i in range(6)]
for m in (42, 1 << 6, 1 << 7, (1 << 6) | (1 << 8)):
    A = append(A, m)
special = {9, 18, 36, 21, 42}
Z = sum(1 << i for i in (7, 8, 9))
single = {m: append(A, Z | m) for m in range(1, 64) if m != 42}
single = {m: G for m, G in single.items() if not path6(G)}
stats, copnums, profiles = Counter(), Counter(), Counter()
first = None
for m, q in combinations(sorted(single), 2):
    if {m, q} <= special:
        continue
    for e in (0, 1):
        stats["mixed_extensions_tested"] += 1
        G = append(single[m], Z | q | (e << 10))
        if path6(G):
            continue
        stats["joint_P6_free"] += 1
        B = [s | (1 << v) for v, s in enumerate(G)]
        cases = []
        for a, b, c in ((0, 2, 4), (0, 4, 2), (2, 4, 0)):
            R = component(B, a, b)
            W = guarded(B, R)
            cases.append((R, W, bool(W[c] & 64)))
        profile = tuple(s for _, _, s in cases)
        profiles[profile] += 1
        if not all(profile):
            continue
        stats["same_x_survives_all_three"] += 1
        U = (1 << len(B)) - 1
        expand = np.zeros(U + 1, dtype=np.uint16)
        for t in range(1, U+1):
            expand[t] = int(expand[t & (t-1)]) | B[(t & -t).bit_length()-1]
        games = {p: unrestricted(B, p, expand) for p in (1, 2, 3)}
        c = next((p for p in games if not games[p][0]), ">=4")
        copnums[c] += 1
        if first is None or c == ">=4":
            first = (m, q, e, cases, games)
print("individually P6-free extension masks", sorted(single))
print("counts", dict(stats), "guard_profiles", dict(profiles),
      "cop_numbers", dict(copnums), "first_certificate", first)
```
