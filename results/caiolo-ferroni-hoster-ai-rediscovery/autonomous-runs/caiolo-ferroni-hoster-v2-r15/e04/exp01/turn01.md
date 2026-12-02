```python
from collections import Counter
from functools import cache
from time import monotonic

# V = W + C, dim W = 4. In C the low four bits are quotient
# coordinates; bit 16 is the fifth coordinate of the original kernel.
def bits(S):
    while S:
        b = S & -S
        yield b.bit_length() - 1
        S -= b

@cache
def adjoin(S, v):
    if (S >> v) & 1:
        return S
    return S | sum(1 << (u ^ v) for u in bits(S))

def span(vectors):
    S = 1
    for v in vectors:
        S = adjoin(S, v)
    return S

spaces = {1}
layer = {1}
for j in range(5):
    layer = {adjoin(S, v) for S in layer for v in range(1, 32)
             if not ((S >> v) & 1)}
    spaces.update(layer)
spaces = sorted(spaces)
dim = {S: S.bit_count().bit_length() - 1 for S in spaces}
subs = {S: [T for T in spaces if T & ~S == 0] for S in spaces}

@cache
def gauss(n, k):
    if k == 0 or k == n:
        return 1
    return gauss(n-1, k-1) + (1 << k)*gauss(n-1, k)

@cache
def injections(n, j):
    a = 1
    for i in range(j):
        a *= (1 << n) - (1 << i)
    return a if j <= n else 0

def seed(full, thin, keep):
    fullC = {c | e for c in full for e in (0, 16)}
    if keep:
        fullC.add(16)
    fm = sum(1 << c for c in fullC)
    tm = sum(1 << c for c in thin)
    # U has type (D=projection_C U, T=U intersect C, k=dim(U intersect W)).
    types = []
    for D in spaces:
        f = D & fm
        for T in subs[D]:
            if span(bits(f | (T & tm))) != D:
                continue
            for k in range(5 - dim[D] + dim[T]):
                if not k or f or keep:
                    types.append((D, T, k))
    types.sort(key=lambda z: dim[z[0]] + z[2])
    index = {typ: i for i, typ in enumerate(types)}
    rows = []
    for D, T, k in types:
        row = []
        for E in subs[D]:
            X = E & T
            for Y in subs[X]:
                j = dim[X] - dim[Y]
                for h in range(k-j+1):
                    i = index.get((E, Y, h))
                    if i is not None:
                        # Graph map on E lifts the parent graph map.
                        # On X its kernel is exactly Y.
                        count = (gauss(k, h)*injections(k-h, j)
                                 << ((k-h)*(dim[E]-dim[X])))
                        row.append((i, count))
        rows.append(row)
    assert types[-1] == (2**32-1, 2**32-1, 4)
    return types, rows

def states(D, T, k, line1, line2):
    r = dim[D] + k
    if line1:
        L = span(line1)
        gap = 2 - dim[L & T]
        first = [(1, r)] if gap == 0 else [(0, r)]
        if gap == 2:
            first.append((1, r+1))
    else:
        L = 1
        first = [(0, r)]
    if not line2:
        return first
    M = span(line2)
    TM = adjoin(adjoin(T, line2[0]), line2[1])
    out = []
    for b, rb in first:
        # Rank after adjoining the two old endpoints of line 2,
        # accounting for whether point 1 still contributes a dimension.
        gap = r + 2 - dim[M & T] + int(bool(b and L & ~TM)) - rb
        assert gap in (0, 1, 2)
        out.append((b | (2 if gap == 0 else 0), rb))
        if gap == 2:
            out.append((b | 2, rb+1))
    return sorted(out, key=lambda p: p[1])

def gamma(types, rows, l1=None, l2=None):
    computed = []
    pool = []
    intern = {}
    top = []
    for i, ((D, T, k), row) in enumerate(zip(types, rows)):
        here = []
        computed.append(here)
        for mask, r in states(D, T, k, l1, l2):
            counts = Counter()
            for j, mult in row:
                for m, q, idx in computed[j]:
                    if 0 < q < r and not (m & ~mask):
                        counts[idx] += mult
            a = [1] + [0]*((1 << max(0, r-1))-1)
            for idx, mult in counts.items():
                q, vec = pool[idx]
                start = 1 << (q-1)
                for s, n in enumerate(vec):
                    a[start+s] += mult*n
            key = (r, tuple(a))
            idx = intern.get(key)
            if idx is None:
                idx = intern[key] = len(pool)
                pool.append(key)
            here.append((mask, r, idx))
            if r == 9:
                top.append(a)
    assert len(top) == 1
    a = top[0]
    b = a[:]
    for j in range(8):
        for s in range(256):
            if s & (1 << j):
                b[s] -= b[s ^ (1 << j)]
    g = [0]*5
    for s in range(128):
        if not (s & (s << 1)):
            g[s.bit_count()] += b[255 ^ s]
    return tuple(g), tuple(a[1 << j] for j in range(8)), a[-1]

seeds = [
    ("AG", (1,), (2,4,8), False),
    ("PG", (1,), (2,4,8), True),
    ("extra-thin", (1,), (2,3,4,8), False),
    ("two-full", (1,2), (3,4,8), False),
    ("three-full", (1,2,3), (4,8), False),
]
for name, full, thin, keep in seeds:
    start = monotonic()
    types, rows = seed(full, thin, keep)
    A = (1, 4)
    pairs = [("shared-affine", (1, 8)), ("shared-coloop", (17, 4)),
             ("skew", (17, 8))]
    if 2 in full:
        pairs += [("cross-shared-coloop", (2, 4)), ("cross-skew", (2, 8))]
    def corner(a, b):
        return gamma(types, rows, a, b)[0]
    base, levels, flags = gamma(types, rows)
    first = corner(A, None)
    if name == "AG":
        assert base[0] == 9765
    print(name, "seed-types", len(types), "rank-sizes", levels,
          "maximal-flags", flags, "G00", base, "G10", first, flush=True)
    for label, B in pairs:
        second = corner(None, B)
        both = corner(A, B)
        print(name, label, "G01", second, "G11", both, flush=True)
    print("seconds", round(monotonic()-start, 2), flush=True)
```
