```python
from itertools import accumulate, product
from random import Random
import numpy as np


def insert(basis, x):
    while x:
        p = x.bit_length() - 1
        if p not in basis:
            basis[p] = x
            return True
        x ^= basis[p]
    return False


def verify(params):
    s = len(params)
    d = tuple(i for i, t in enumerate(params) for _ in range(t))[1:]
    step = tuple(1 << i for i in d)
    widths = (s,) + tuple(s - i for i in d)
    offsets = tuple(accumulate((0,) + widths[:-1]))
    M = 1 << sum(widths)
    ids = np.arange(M, dtype=np.uint32)
    u, *v = [((ids >> o) & ((1 << w) - 1)).astype(np.uint16)
             for o, w in zip(offsets, widths)]

    def digits(a):
        W = u.copy()
        for ai, wi, vi in zip(a, step, v):
            if ai:
                W += (ai * wi) * vi
        return tuple(int.from_bytes(
            np.packbits((W >> j) & 1, bitorder="little").tobytes(), "little"
        ) for j in range(s))

    def weight(a):
        return sum(ai * wi for ai, wi in zip(a, step))

    # Digit j is [z^(2^j)](1+z)^W over F_2. A difference of
    # multi-order a introduces a factor divisible by z^weight(a).
    # Thus the full grid's digit columns are spanned by this down-set.
    grid = product(*(range(1 << w) for w in widths[1:]))
    A = sorted((a for a in grid if weight(a) <= 1 << (s - 1)),
               key=lambda a: (sum(bool(x) for x in a), weight(a), a))
    D = {a: digits(a) for a in A}

    groups = {}
    for a in A:
        support = tuple(i for i, x in enumerate(a) if x)
        basis = groups.setdefault(support, {})
        # binom(a_i,b_i) is odd exactly for binary submasks b_i of a_i.
        subs = list(product(*([b for b in range(x + 1) if (b & x) == b]
                               for x in a)))
        for j in range(s):
            col = 0
            for b in subs:
                col ^= D[b][j]
            if weight(a) > 1 << j:
                assert col == 0
            insert(basis, col)
    profile = [sum(len(B) for S, B in groups.items() if len(S) == k)
               for k in range(len(d) + 1)]

    # Retain original Gray coordinates, not finite-difference columns.
    # Masks 0 and e_j span every digit column at the same a.
    basis, kept = {}, []
    for a in A:
        top = D[a][-1]
        for h, col in [(0, top)] + [(1 << j, top ^ D[a][j])
                                     for j in range(s - 1)]:
            if insert(basis, col):
                kept.append((a, h, col))
    assert len(kept) == sum(profile)

    def coord_id(a, h):
        z = 0
        for ai, w in zip(a, widths[1:]):
            z = (z << w) | ai
        return (z << (s - 1)) | h

    bits = np.stack([np.unpackbits(
        np.frombuffer(col.to_bytes((M + 7) // 8, "little"), dtype=np.uint8),
        bitorder="little", count=M) for _, _, col in kept])
    packed = np.packbits(bits.T, axis=1, bitorder="little")
    words = [int.from_bytes(row.tobytes(), "little") for row in packed]
    C = set(words)
    assert words[0] == 0 and len(C) == M
    print("parameters:", params, "length:", M // 2, "distinct projected words:", len(C))
    print("support ranks, sizes 0 through 6:", profile, "rank:", len(kept))
    print("independent original coordinate IDs:", [coord_id(a, h) for a, h, _ in kept])

    # The probes only accelerate rejection. Every survivor is tested
    # against every word. Since 0 belongs to C, no x outside C can stabilize C.
    probes = Random(20261203).sample(words, 64)
    candidates = [x for x in words if all((x ^ c) in C for c in probes)]
    K = {x for x in candidates if all((x ^ c) in C for c in words)}
    print("after probes:", len(candidates), "exact stabilizers:", len(K),
          "rejected translations in C:", M - len(K))

    gen_ids = [1 << (o + w - 1) for o, w in zip(offsets, widths)]
    gen_ids.append((1 << (s - 1)) - 1)
    span = {0}
    for i in gen_ids:
        span |= {x ^ words[i] for x in span}
    print("kernel generator message IDs:", gen_ids,
          "generate precisely the stabilizers:", span == K,
          "kernel dimension:", len(K).bit_length() - 1)
    assert len(K) == 1 << (len(K).bit_length() - 1)

    # Additional inequivalence certificate: rank on the zero kernel block
    # (all a_i even and Gray mask of even parity, Proposition 5.1).
    block_basis, block_size = {}, 0
    for a in product(*(range(0, 1 << w, 2) for w in widths[1:])):
        dj = D[a] if a in D else digits(a)
        for h in range(1 << (s - 1)):
            if h.bit_count() % 2 == 0:
                col = dj[-1]
                for j in range(s - 1):
                    if h & (1 << j):
                        col ^= dj[j]
                insert(block_basis, col)
                block_size += 1
    print("zero kernel block size:", block_size, "punctured rank:", len(block_basis))


verify((3, 4, 0))
verify((2, 1, 2, 2))
```
