```python
from collections import Counter
from math import gcd
import numpy as np

def necklaces(m):
    a = [0] * (m + 1)
    def gen(t, p, w):
        if t > m:
            if m % p == 0:
                yield w
            return
        v = a[t - p]
        a[t] = v
        yield from gen(t + 1, p, (w << 1) | v)
        if v == 0:
            a[t] = 1
            yield from gen(t + 1, t, (w << 1) | 1)
    return gen(1, 1, 0)

def rank(w, n):
    s = 1
    while s < n:
        w = w ^ (w >> s)
        s *= 2
    return w

def rot(w, j, n):
    return ((w << j) & ((1 << n) - 1)) | (w >> (n - j))

def lift(b, m):
    x = np.zeros(b.size, dtype=np.uint64)
    for i in reversed(range(m)):
        x <<= 2
        x |= 3 - (2 * ((b >> i) & 1))
    return x

def search(m):
    n, block = 2 * m, 65536
    maxima = np.fromiter(necklaces(m), dtype=np.uint32)
    expected, rem = divmod(sum(1 << gcd(m, j) for j in range(m)), m)
    assert rem == 0 and maxima.size == expected

    for start in range(0, expected, block):
        chunk = maxima[start:start + block]
        w = chunk.copy()
        best = rank(w, m)
        for _ in range(1, m):
            w = rot(w, 1, m)
            np.maximum(best, rank(w, m), out=best)
        chunk[:] = best
    maxima.sort()
    assert np.all(maxima[1:] > maxima[:-1])
    order = maxima[::-1]
    assert int(order[0]) == (1 << m) - 1 and int(order[-1]) == 0

    unit = hits = 0
    nonunit = Counter()
    for start in range(0, expected - 1, block):
        r = order[start:min(start + block + 1, expected)]
        b = r ^ (r >> 1)
        x = lift(b, m)
        ranks = rank(x, n)
        assert np.all(ranks[1:] > ranks[:-1])
        if start == 0:
            assert int(x[0]) == (1 << (n - 1)) - 1
        if start + len(r) == expected:
            assert int(x[-1]) == (1 << n) - 1

        delta = x[1:] ^ x[:-1]
        bad = np.flatnonzero(delta & (delta - 1))
        unit += delta.size - bad.size
        for i in bad.tolist():
            u, A, B = int(b[i]), int(x[i]), int(x[i + 1])
            p = next(j for j in range(1, m + 1) if m % j == 0 and rot(u, j, m) == u)
            root_weight = 2 * p - (u >> (m - p)).bit_count()
            exempt = p < m and root_weight % 2 == 1
            displayed = (A ^ B).bit_count()
            graph = min((A ^ rot(B, j, n)).bit_count() for j in range(n))
            nonunit[(exempt, displayed, graph)] += 1
            if not exempt:
                hits += 1
                if hits == 1:
                    hi, lo = int(r[i]), int(r[i + 1])
                    between = int(maxima.searchsorted(hi, side="left")) - int(
                        maxima.searchsorted(lo, side="right"))
                    ra = [rank(rot(A, j, n), n) for j in range(n)]
                    rb = [rank(rot(B, j, n), n) for j in range(n)]
                    assert between == 0 and min(ra) == ra[0] < rb[0] == min(rb)
                    print("HIT", dict(n=n, A=f"{A:0{n}b}", B=f"{B:0{n}b}",
                          half_max_ranks=(hi, lo), maxima_strictly_between=between,
                          rotation_ranks_A=ra, rotation_ranks_B=rb,
                          predecessor_root_length=2*p, predecessor_root_weight=root_weight,
                          displayed_distance=displayed, minimum_rotational_distance=graph),
                          flush=True)

    assert unit + sum(nonunit.values()) == expected - 1
    print(dict(n=n, tail_necklaces=expected, consecutive_pairs=expected-1,
               displayed_distance_one=unit, nonexempt_hits=hits,
               nonunit_by_exempt_displayed_graph=dict(sorted(nonunit.items()))), flush=True)

for m in (24, 25, 26):
    search(m)
```
