```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd
from random import Random
from time import monotonic
import numpy as np

def positions(x):
    while x:
        a = x & -x
        yield a.bit_length() - 1
        x ^= a

def rot(x, t, n):
    return ((x << t) & ((1 << n) - 1)) | (x >> (n - t))

def necklace_min(x, n):
    y = x.copy()
    for _ in range(1, n):
        x = rot(x, 1, n)
        np.minimum(y, x, out=y)
    return y

def representatives(n):
    # For each possible gcd(t,n), a unit takes t to g=gcd(t,n).
    # Translate a run start to zero. On each g-cycle, 2r transition
    # positions and a phase specify a pattern with r runs.
    pop8 = np.array([i.bit_count() for i in range(256)], dtype=np.uint8)
    necks = []
    for g in range(1, n):
        if n % g:
            continue
        m = n // g

        @lru_cache(None)
        def patterns(j, r):
            pref = [0]
            for i in range(m):
                pref.append(pref[-1] | (1 << (j + g*i)))
            if r == 0:
                return np.array([0, pref[-1]], dtype=np.uint32)
            endpoints = (combinations(range(m), 2*r) if j else
                         ((0,) + z for z in combinations(range(1, m), 2*r-1)))
            vals = []
            for z in endpoints:
                a = 0
                for i in range(0, len(z), 2):
                    a |= pref[z[i+1]] ^ pref[z[i]]
                vals.append(a)
                if j:
                    vals.append(pref[-1] ^ a)
            return np.array(vals, dtype=np.uint32)

        def visit(j, left, x):
            if j == g:
                sizes = pop8[x.view(np.uint8).reshape(-1, 4)].sum(axis=1)
                x = x[sizes <= n//2]
                if x.size:
                    necks.append(np.unique(necklace_min(x, n)))
                return
            for r in range(int(j == 0), min(left, m//2) + 1):
                y = (x[:, None] | patterns(j, r)[None, :]).ravel()
                visit(j+1, left-r, y)

        visit(0, 3, np.array([0], dtype=np.uint32))
        patterns.cache_clear()

    x = np.unique(np.concatenate(necks))
    best = x.copy()
    for u in range(2, n):
        if gcd(u, n) != 1:
            continue
        y = np.zeros_like(x)
        for k in range(0, n, 8):
            lut = [0] * 256
            for z in range(1, 256):
                j = k + (z & -z).bit_length() - 1
                lut[z] = lut[z & (z-1)] | ((1 << ((u*j) % n)) if j < n else 0)
            y |= np.array(lut, dtype=np.uint32)[(x >> k) & 255]
        np.minimum(best, necklace_min(y, n), out=best)
    return list(map(int, np.unique(best)))

@lru_cache(None)
def dot_tables(b):
    # Bit v of h[u] is <u,v> over F_2.
    length = 1 << b
    allbits = (1 << length) - 1
    h = [0]
    for i in range(b):
        s = 1 << i
        a = (allbits // ((1 << s) + 1)) << s
        h += [x ^ a for x in h]
    return allbits, h

def verified(cols, masks, b):
    for m in masks:
        piv = [0] * b
        rank = 0
        for j in positions(m):
            x = cols[j]
            while x:
                k = x.bit_length() - 1
                if not piv[k]:
                    piv[k] = x
                    rank += 1
                    break
                x ^= piv[k]
        if rank != b:
            return False
    return True

def basis_trial(n, B, masks, trial):
    rng = Random((B << 16) + (n << 8) + trial)
    I = list(positions(B))
    O = list(positions(((1 << n) - 1) ^ B))
    b = len(I)
    cols = [0] * n
    for i, j in enumerate(I):
        cols[j] = 1 << i
    normals = [[1 << i for i, j in enumerate(I) if not ((m >> j) & 1)]
               for m in masks]
    allbits, h = dot_tables(b)
    order = O.copy()
    rng.shuffle(order)
    for j in order:
        inc = [a for a, m in enumerate(masks) if (m >> j) & 1]
        allowed = allbits
        for a in inc:
            accept = 0
            for u in normals[a]:
                accept |= h[u]
            allowed &= accept
            if not allowed:
                return None
        start = rng.randrange(1 << b)
        tail = allowed >> start
        v = (start + (tail & -tail).bit_length() - 1 if tail
             else (allowed & -allowed).bit_length() - 1)
        cols[j] = v
        for a in inc:
            p = 0
            new = []
            for u in normals[a]:
                if (u & v).bit_count() & 1:
                    if not p:
                        p = u
                        continue
                    u ^= p
                new.append(u)
            assert p
            normals[a] = new

    assert verified(cols, masks, b)
    dual = [0] * n
    for k, j in enumerate(O):
        dual[j] = 1 << k
        for i in positions(cols[j]):
            dual[I[i]] |= 1 << k
    full = (1 << n) - 1
    assert verified(dual, [full ^ m for m in masks], n-b)
    return cols

begin = monotonic()
for n, allowance in [(25, 75), (27, 95), (29, 100)]:
    started = monotonic()
    deadline = min(begin + 282, started + allowance)
    reps = representatives(n)
    close = Counter()
    bounded = Counter()
    todo = []
    for B in reps:
        masks = tuple(dict.fromkeys(rot(B, t, n) for t in range(n)))
        ds = sorted((m & ~B).bit_count() for m in masks if m != B)
        assert ds and 1 <= ds[0] <= 3
        close[ds[0]] += 1
        # The largest six conditional pair masses upper-bound the sum
        # for every pivot in every cluster. Distances are dual-invariant.
        if 2 * sum(1 << (n-d) for d in ds[:6]) <= (1 << n):
            bounded[ds[0]] += 1
        else:
            todo.append((B, masks))
    print("n", n, "small-side affine classes by minimum positive distance",
          sorted(close.items()), "six-term bound", sorted(bounded.items()),
          "basis targets", len(todo), flush=True)

    hist = Counter()
    example = None
    attempts = Counter()
    for trial in range(64):
        if not todo or monotonic() >= deadline:
            break
        remaining = []
        for k, (B, masks) in enumerate(todo):
            if monotonic() >= deadline:
                remaining.extend(todo[k:])
                break
            attempts[B] += 1
            cols = basis_trial(n, B, masks, trial)
            if cols is None:
                remaining.append((B, masks))
            else:
                hist[trial+1] += 1
                if example is None or trial+1 > example[0]:
                    example = (trial+1, hex(B), cols)
        todo = remaining

    assert sum(close.values()) == sum(bounded.values()) + sum(hist.values()) + len(todo)
    print("verified primal AND dual, by successful attempt", sorted(hist.items()),
          "unresolved", len(todo), "seconds", round(monotonic()-started, 2))
    print("example (attempt, B hex, binary columns as integers)", example)
    print("unresolved by attempts actually made",
          sorted(Counter(attempts[B] for B, _ in todo).items()))
    print("unresolved hex masks" if len(todo) <= 150 else "first 150 unresolved hex masks",
          [format(B, "x") for B, _ in todo[:150]], flush=True)
```
