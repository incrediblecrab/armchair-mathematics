```python
from math import comb
from collections import Counter
import numpy as np
from sympy import primerange

UNIT = sum(1 << (16*s) for s in range(4))
GUARD = np.uint64(32768 * UNIT)

def pack(v):
    return sum(int(x) << (16*s) for s, x in enumerate(v))

def positions(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length() - 1
        bits ^= b

def scatter(word, indices):
    return sum(1 << indices[j] for j in positions(word))

def join(n, p, known, states, exact_coeff):
    m = n - 3
    a, r = divmod(m, p)
    assert a in (1, 2) and r + 3 < p
    kernel = [(-1)**i * comb(r, i) % p for i in range(r+1)]
    coeff = {
        h*p+i: (-1)**h * comb(a, h) * c % p
        for h in range(a+1) for i, c in enumerate(kernel)
    }
    assert all(c % p == coeff.get(i, 0) for i, c in enumerate(exact_coeff))
    active = sorted({i+s for i in coeff for s in range(4)})
    support = sum(1 << k for k in active)
    cols = {k: tuple(coeff.get(k-s, 0) for s in range(4)) for k in active}
    free = list(positions(support & ~known))
    cut = min(len(free), (len(free) + min(4, len(states).bit_length()-1) + 1)//2)
    left, right = free[:cut], free[cut:]
    bias = np.uint64((32768-p) * UNIT)
    pp = np.uint64(p)

    def reduce_lanes(z):
        return z - ((((z + bias) & GUARD) >> np.uint64(15)) * pp)

    def table(indices):
        v = np.empty(1 << len(indices), dtype=np.uint64)
        v[0] = 0
        for j, k in enumerate(indices):
            h = 1 << j
            v[h:2*h] = reduce_lanes(v[:h] + np.uint64(pack(cols[k])))
        return v

    L, R = table(left), table(right)
    order = np.argsort(L, kind="stable")
    S = L[order]
    del L
    out, cache, per_parent = [], {}, []
    for state in states:
        t = [0]*4
        for k in positions(state & support):
            for s, c in enumerate(cols[k]):
                t[s] -= c
        target = pack([v % p for v in t])
        if target not in cache:
            Q = reduce_lanes(np.uint64(target + p*UNIT) - R)
            at = np.searchsorted(S, Q)
            hits = np.flatnonzero(S[np.minimum(at, len(S)-1)] == Q)
            extensions = []
            for j in hits:
                i = int(at[j])
                b = scatter(int(j), right)
                while i < len(S) and S[i] == Q[j]:
                    extensions.append(b | scatter(int(order[i]), left))
                    i += 1
            cache[target] = extensions
        extensions = cache[target]
        per_parent.append(len(extensions))
        out.extend(state | e for e in extensions)
    assert len(out) == len(set(out))
    print("join", n, p, "free", len(free), "parents", len(states),
          "matches", len(out), flush=True)
    return known | support, out, per_parent

for n in (8240, 8246, 8247):
    m = n - 3
    exact_coeff = [1]
    for i in range(1, m+1):
        exact_coeff.append(-exact_coeff[-1] * (m-i+1) // i)
    known, states = 1, [0]  # F(0)=0 by complementation; every other bit is free.
    for p in reversed(list(primerange(8147, m+1))):
        known, states, _ = join(n, p, known, states, exact_coeff)

    w = n - 8147 + 1
    mask = (1 << w) - 1
    assert known == mask | (mask << 8147)
    def ends(x):
        return (hex(x & mask), hex((x >> 8147) & mask))

    parents = states[:]
    known, states, counts = join(n, 4111, known, states, exact_coeff)
    print("4111 per end (left hex, right hex, matches):",
          [(*ends(x), c) for x, c in zip(parents, counts)], flush=True)
    for p in (4099, 4093):
        known, states, _ = join(n, p, known, states, exact_coeff)

    cmask = (1 << (n - 2*4093 + 1)) - 1
    assert known == mask | (cmask << 4093) | (mask << 8147)
    print("checkpoint", n, "starts (0,4093,8147); bit 0 is first at each start:",
          [(ends(x)[0], hex((x >> 4093) & cmask), ends(x)[1]) for x in states],
          flush=True)
```
