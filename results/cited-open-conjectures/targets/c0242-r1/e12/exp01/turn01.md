```python
import math
import numpy as np
from sympy import primerange

def columns(r, p):
    c = [(-1)**i * math.comb(r, i) % p for i in range(r + 1)]
    return np.array([[c[t-s] if 0 <= t-s <= r else 0 for s in range(4)]
                     for t in range(r + 4)], dtype=np.int32)

def subsets(A, p):
    S = np.zeros((1 << len(A), 4), dtype=np.int32)
    for i, v in enumerate(A):
        h = 1 << i
        S[h:2*h] = (S[:h] + v) % p
    return S

def lookup(A, p, normalize=False):
    S = subsets(A, p)
    ids = np.arange(0, len(S), 2 if normalize else 1, dtype=np.int32)
    powers = np.array([1, p, p*p, p**3], dtype=np.int64)
    keys = S[ids] @ powers
    order = np.argsort(keys)
    return np.append(keys[order], np.int64(p**4)), ids[order], powers

def matches(targets, right_sums, table, p):
    # For every parent j, enumerate ALL (x,y) with left[x]=target[j]+right[y].
    keys, ids, powers = table
    wanted = (((targets[:, None, :] + right_sums[None, :, :]) % p)
              @ powers).ravel()
    lo = np.searchsorted(keys, wanted)
    hits = np.flatnonzero(keys[lo] == wanted)
    hi = np.searchsorted(keys, wanted[hits], side="right")
    for h, stop in zip(hits, hi):
        j, y = divmod(int(h), len(right_sums))
        for x in ids[lo[h]:stop]:
            yield j, int(x), y

def solve(n):
    m = n - 3
    # Bit i of L is F(i); bit i of R is F(n-i). Only use orders >=m.
    orders = [q for q in (8254, 8258, 8259) if m <= q <= n]
    ties = []
    for q in orders:
        w = n - q + 1
        rev = [int(f"{x:0{w}b}"[::-1], 2) for x in range(1 << w)]
        ties.append(((1 << w) - 1, rev))

    parents, old = [(0, 0)], 0
    history = []
    for p in reversed(list(primerange(8147, 8244))):
        p = int(p)
        e = n - p + 1
        A = columns(m-p, p)
        assert len(A) == e
        B = A[::-1]
        table = lookup(A[old:], p, normalize=(old == 0))
        right = subsets(B[old:], p)
        chunks = [(i, (1 << min(8, old-i)) - 1,
                   subsets(A[i:min(i+8, old)], p),
                   subsets(B[i:min(i+8, old)], p))
                  for i in range(0, old, 8)]
        out = []
        batch = max(1, 65536 // len(right))
        for start in range(0, len(parents), batch):
            group = parents[start:start+batch]
            targets = np.zeros((len(group), 4), dtype=np.int32)
            for i, mask, LA, RB in chunks:
                targets += (RB[[(r >> i) & mask for l, r in group]]
                            - LA[[(l >> i) & mask for l, r in group]])
            for j, x, y in matches(targets, right, table, p):
                l, r = group[j]
                l, r = l | (x << old), r | (y << old)
                if old or all((l & mask) == rev[r & mask] for mask, rev in ties):
                    out.append((l, r))
        parents, old = out, e
        assert (0, 0) in parents
        history.append((p, len(parents)))
    print("END", n, history, flush=True)

    b = 4127
    tied = 4127 if n <= 8257 else 4129
    off, w = tied-b, n-2*tied+1
    e = n - 2*b + 1
    free = [i for i in range(e) if not off <= i < off+w]
    assert len(free) == (0 if n <= 8257 else 4)
    center = []
    per_end = []
    for l, r in parents:
        fixed = (l & ((1 << w)-1)) << off
        assert all(((l >> i) & 1) == ((r >> (w-1-i)) & 1) for i in range(w))
        before = len(center)
        for mask in range(1 << len(free)):
            c = fixed | sum(((mask >> j) & 1) << t for j, t in enumerate(free))
            if n >= 8258:
                A = columns(m - 2*b, b)
                d = np.array([((l >> t) & 1) - 2*((c >> t) & 1)
                              + ((r >> (e-1-t)) & 1) for t in range(e)])
                if np.any((d @ A) % b):
                    continue
            center.append((l, r, c))
        per_end.append(len(center)-before)
    print("CENTER", n, "ends", len(parents), "tried/end", 1 << len(free),
          "passed/end", per_end, flush=True)

    p = 4111
    A = columns(m - 2*p, p)
    E = len(A)
    assert E == e+32
    table = lookup(A[:16], p)
    right = subsets(-A[-16:], p)
    joined = []
    per_center = []
    for l, r, c in center:
        ends = np.array([((l >> t) & 1) + ((r >> (E-1-t)) & 1)
                         for t in range(E)], dtype=np.int64)
        mid = np.array([(c >> t) & 1 for t in range(e)], dtype=np.int64)
        target = ((ends @ A) * pow(2, -1, p) - mid @ A[16:-16]) % p
        before = len(joined)
        for j, x, y in matches(target[None, :], right, table, p):
            full = x | (c << 16) | (y << (16+e))
            v = np.array([(full >> t) & 1 for t in range(E)])
            assert not np.any(((ends-2*v) @ A) % p)
            joined.append((l, r, full))
        per_center.append(len(joined)-before)
    assert (0, 0, 0) in joined
    print("JOIN4111", n, "passed/center", per_center,
          "records (hex L,R,C; C bit 0 = F(4111))",
          [(hex(l), hex(r), hex(c)) for l, r, c in joined], flush=True)

for n in range(8256, 8262):
    solve(n)
```
