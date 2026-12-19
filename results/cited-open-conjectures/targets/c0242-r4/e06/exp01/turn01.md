```python
from math import comb, isqrt
from time import monotonic
import numpy as np

def primes_for(n):
    return [p for p in range(n, n // 2, -1)
            if p >= 3 and p % 2 and all(p % q for q in range(3, isqrt(p) + 1, 2))]

def subset_sums(cols, add):
    a = [0]
    for c in cols:
        a += [add(x, c) for x in a]
    return a

def selected(mask, cols, add):
    total = 0
    while mask:
        b = mask & -mask
        total = add(total, cols[b.bit_length() - 1])
        mask ^= b
    return total

def extend(n, p, old, states):
    s = n - p
    d = s + 1
    h = p.bit_length()
    unit = sum(1 << (j * (h + 1)) for j in range(4))
    high = unit << h
    bias = unit * ((1 << h) - p)

    # Four separate base-2^(h+1) digits; the high bit detects reduction mod p.
    def add(a, b):
        z = a + b
        return z - ((((z + bias) & high) >> h) * p)

    def pack(c, y):
        return sum(((c * y**j) % p) << (j * (h + 1)) for j in range(4))

    coeff = [(-1)**k * comb(s, k) for k in range(d)]
    pos = [pack(c, 2*k-s) for k, c in enumerate(coeff)]
    neg = [pack(-c, 2*k-s) for k, c in enumerate(coeff)]
    rev = pos[::-1]

    def scores(words, cols):
        words = set(words)
        if len(words) < 64:
            return {m: selected(m, cols, add) for m in words}
        tables = [subset_sums(cols[i:i+8], add) for i in range(0, len(cols), 8)]
        out = {}
        for m in words:
            x, total = m, 0
            for tab in tables:
                if not x:
                    break
                total = add(total, tab[x & 255])
                x >>= 8
            out[m] = total
        return out

    ls = scores((l for l, r in states), neg[:old])
    rs = scores((r for l, r in states), rev[:old])
    groups = {}
    for l, r in states:
        groups.setdefault(add(ls[l], rs[r]), []).append((l, r))

    start = max(old, 1)  # F(0)=0
    left = subset_sums(pos[start:], add)
    right = subset_sums(rev[old:], add)
    out = []

    def emit(prefixes, i, j):
        a, b = i << start, j << old
        out.extend((l | a, r | b) for l, r in prefixes)

    if len(groups) > len(left) and len(left) * len(right) <= 65536:
        minus_right = subset_sums(neg[::-1][old:], add)
        for i, a in enumerate(left):
            for j, b in enumerate(minus_right):
                prefixes = groups.get(add(a, b))
                if prefixes is not None:
                    emit(prefixes, i, j)
    else:
        buckets = {}
        for i, a in enumerate(left):
            buckets.setdefault(a, []).append(i)
        if len(groups) <= 4 or len(groups) * len(right) < 100000:
            for target, prefixes in groups.items():
                for j, b in enumerate(right):
                    for i in buckets.get(add(target, b), ()):
                        emit(prefixes, i, j)
        else:
            keys = np.array(sorted(buckets) + [1 << (4 * (h + 1))], dtype=np.int64)
            rv = np.array(right, dtype=np.int64)
            for target, prefixes in groups.items():
                wanted = add(rv, target)
                idx = np.searchsorted(keys, wanted)
                for j in np.flatnonzero(keys[idx] == wanted).tolist():
                    for i in buckets[int(wanted[j])]:
                        emit(prefixes, i, j)
    return d, out

def reverse_bits(x, width):
    r = 0
    for _ in range(width):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r

def exact_columns(n):
    return [tuple((-1)**k * comb(n, k) * (2*k-n)**j for j in range(4))
            for k in range(n+1)]

def exact_finish(n, d, states):
    from operator import add
    cols = exact_columns(n)
    # Each |M_j| <= 2^n n^3 < B. Successive reductions mod B prove
    # M_0+B*M_1+B^2*M_2+B^3*M_3=0 iff all four integer moments are zero.
    B = 1 << (n + 3*n.bit_length() + 1)
    w = [sum(x * B**j for j, x in enumerate(col)) for col in cols]
    stop = n + 1 - d
    mid = (d + stop) // 2
    table = {}
    for i, a in enumerate(subset_sums(w[d:mid], add)):
        table.setdefault(a, []).append(i)
    right = subset_sums(w[mid:stop], add)
    solutions = []
    for l, r in states:
        outside = l | (reverse_bits(r, d) << stop)
        target = -selected(outside, w, add)
        for j, b in enumerate(right):
            for i in table.get(target-b, ()):
                mask = outside | (i << d) | (j << mid)
                support = [k for k in range(n+1) if mask >> k & 1]
                moments = tuple(sum(cols[k][t] for k in support) for t in range(4))
                assert moments == (0, 0, 0, 0)
                solutions.append(mask)
    return solutions

def crosscheck(n):
    cols = exact_columns(n)
    rows = []
    for mask in range(0, 1 << (n+1), 2):
        support = [k for k in range(n+1) if mask >> k & 1]
        rows.append((mask, tuple(sum(cols[k][j] for k in support) for j in range(4))))
    exact = {mask for mask, m in rows if not any(m)}
    states, d = [(0, 0)], 0
    for p in primes_for(n):
        d, states = extend(n, p, d, states)
        rows = [(mask, m) for mask, m in rows if all(x % p == 0 for x in m)]
        low = (1 << d) - 1
        expected = {(mask & low, reverse_bits(mask >> (n+1-d), d)) for mask, _ in rows}
        assert len(states) == len(expected) and set(states) == expected, (n, p)
    hits = exact_finish(n, d, states)
    assert len(hits) == len(exact) and set(hits) == exact, n

for n in range(4, 16):
    crosscheck(n)
print("Direct-enumeration cross-check passed at every prime and exact finish for n=4..15.",
      flush=True)

def scan(first, last, seconds=250):
    t0 = monotonic()
    for n in range(first, last+1):
        states, d = [(0, 0)], 0
        for p in primes_for(n):
            d, states = extend(n, p, d, states)
        hits = exact_finish(n, d, states)
        assert hits.count(0) == 1
        for mask in hits:
            if mask:
                support = [k for k in range(n+1) if mask >> k & 1]
                moments = [sum((-1)**k * comb(n,k) * (2*k-n)**j for k in support)
                           for j in range(4)]
                print("COUNTEREXAMPLE", n, support, moments, flush=True)
                return
        if n == first or n % 10 == 0 or n == last or monotonic()-t0 >= seconds:
            print("Exhaustively completed, no nonconstant hit:", first, "through", n,
                  flush=True)
        if monotonic()-t0 >= seconds:
            return

scan(214, 512)
```
