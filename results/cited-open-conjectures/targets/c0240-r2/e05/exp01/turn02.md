```python
from pathlib import Path
from random import Random
from time import monotonic
import numpy as np

root = Path("/tmp/translate31-u38yw7ix")
n = 31
ALL = (1 << n) - 1
with np.load(root / "pending.npz", allow_pickle=False) as f:
    pending = {c: list(map(int, f[f"c{c}"])) for c in range(10, 28)}
assert sum(map(len, pending.values())) == 3623

def windows(mask):
    return [[(i + t) % n for i in range(n) if (mask >> i) & 1]
            for t in range(n)]

def rank(vectors):
    piv = {}
    for x in vectors:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

def perpendicular(normals, v):
    q = next(q for q in normals if (v & q).bit_count() & 1)
    return [h ^ q if (h & v).bit_count() & 1 else h
            for h in normals if h != q]

def try_basis(wins, k, rng, attempt):
    # N[t] spans the orthogonal complement of the columns assigned in window t.
    N = [[1 << j for j in range(k)] for _ in range(n)]
    incident = [[] for _ in range(n)]
    for t, w in enumerate(wins):
        for x in w:
            incident[x].append(t)
    order = list(range(n))
    if attempt:
        rng.shuffle(order)
    cols = [0] * n
    for x in order:
        ts = incident[x]
        piv = [0] * k
        other = []
        for t in ts:
            A = N[t]
            if len(A) != 1:
                other.append(A)
                continue
            # The last column of this window must satisfy A[0] . v = 1.
            e = (A[0] << 1) | 1
            while e > 1:
                j = e.bit_length() - 2
                if not piv[j]:
                    piv[j] = e
                    break
                e ^= piv[j]
            if e == 1:
                return None
        eq = [(1 << j, e >> 1, e & 1) for j, e in enumerate(piv) if e]
        free = [1 << j for j, e in enumerate(piv) if not e]
        if len(free) <= 5:
            pool = [0]
            for bit in free:
                pool += [v | bit for v in pool]
            rng.shuffle(pool)
        else:
            pool = (rng.getrandbits(k) for _ in range(48))
        for v in pool:
            for bit, h, rhs in eq:
                if ((h & v).bit_count() ^ rhs) & 1:
                    v ^= bit
            if all(any((h & v).bit_count() & 1 for h in A) for A in other):
                break
        else:
            return None
        cols[x] = v
        for t in ts:
            N[t] = perpendicular(N[t], v)
    return cols

def dual_columns(cols, k):
    normals = [1 << i for i in range(n)]
    for j in range(k):
        row = sum(((v >> j) & 1) << i for i, v in enumerate(cols))
        normals = perpendicular(normals, row)
    assert len(normals) == n - k
    return [sum(((h >> i) & 1) << j for j, h in enumerate(normals))
            for i in range(n)]

todo = {}
cert_masks, cert_cols = [], []
start = monotonic()
print("c input tried closed_by_verified_basis remaining", flush=True)
for c in range(27, 9, -1):
    b = n - c
    rem = []
    tried = 0
    for C in pending[c]:
        if monotonic() - start > 240:
            rem.append(C)
            continue
        tried += 1
        B = ALL ^ C
        k = min(b, c)
        wins = windows(B if b < c else C)
        rng = Random(C)
        for attempt in range(4):
            cols = try_basis(wins, k, rng, attempt)
            if cols is None:
                continue
            if k != b:
                cols = dual_columns(cols, k)
            # Verify from scratch on B, including cases found via the dual.
            assert len(cols) == n and all(0 <= v < (1 << b) for v in cols)
            assert all(rank(cols[i] for i in w) == b for w in windows(B))
            cert_masks.append(C)
            cert_cols.append(cols)
            break
        else:
            rem.append(C)
    todo[f"c{c}"] = np.asarray(rem, dtype=np.uint32)
    print(c, len(pending[c]), tried, len(pending[c]) - len(rem), len(rem),
          flush=True)

np.savez_compressed(root / "bases2.npz", C=np.asarray(cert_masks, dtype=np.uint32),
                    columns=np.asarray(cert_cols, dtype=np.uint32).reshape(-1, n))
np.savez_compressed(root / "todo2.npz", **todo)
assert len(cert_masks) + sum(map(len, todo.values())) == 3623
print("verified:", len(cert_masks), "remaining:", sum(map(len, todo.values())))
if cert_masks:
    C = cert_masks[0]
    print("sample B:", [i for i in range(n) if not ((C >> i) & 1)])
    print("columns:", cert_cols[0])
```
