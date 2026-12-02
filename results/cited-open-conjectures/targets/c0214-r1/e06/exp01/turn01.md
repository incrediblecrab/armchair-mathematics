```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, lcm

D = lcm(*range(1, 56))

def connected(shape, stride):
    seen = shape & -shape
    while True:
        neighbors = (seen << 1) | (seen >> 1) | (seen << stride) | (seen >> stride)
        new = seen | (shape & neighbors)
        if new == seen:
            return seen == shape
        seen = new

def descent_certificate(shape, stride, chains):
    m = shape.bit_count()
    pred = {}
    bits = shape
    while bits:
        x = bits & -bits
        bits ^= x
        pred[x] = shape & ((x >> 1) | (x >> stride))

    @cache
    def extensions(left, last):
        if not left:
            return (1,)
        counts = [0] * (left.bit_count() + 1)
        bits = left
        while bits:
            x = bits & -bits
            bits ^= x
            if not (pred[x] & left):
                descent = int(last > x)
                for d, a in enumerate(extensions(left ^ x, x)):
                    counts[d + descent] += a
        return tuple(counts)

    A = extensions(shape, 0)
    extensions.cache_clear()
    assert A[m] == 0
    A = A[:m]
    # In a linear extension every descent must be a strict-chain cut.
    for k, ck in enumerate(chains, 1):
        assert ck == sum(A[d] * comb(m-1-d, k-1-d) for d in range(k))
    value = sum(Fraction((-1)**d * a, m * comb(m-1, d))
                for d, a in enumerate(A) if a)
    return value, A

def search(n):
    stride = n + 1  # padding prevents horizontal shifts from wrapping rows
    cells = [1 << (i*stride+j) for i in range(n) for j in range(i, n)]
    parts = [tuple(p for p in range(n, 0, -1) if b & (1 << (p-1)))
             for b in range(1 << n)]
    diagrams = [sum(((1 << p)-1) << (i*stride+i) for i, p in enumerate(lam))
                for lam in parts]
    index = {s: i for i, s in enumerate(diagrams)}
    covers = [(i, index[s | x]) for x in cells for i, s in enumerate(diagrams)
              if not (s & x) and (s | x) in index]

    stats, exact_width = Counter(), Counter()
    best, ties, witness = None, 0, None
    for start, mu in enumerate(diagrams):
        upper = [i for i, s in enumerate(diagrams) if (s & mu) == mu]
        loc = {i: j for j, i in enumerate(upper)}
        edges = [(loc[a], loc[b]) for a, b in covers if a in loc]
        v = [0] * len(upper)
        v[loc[start]] = 1
        score = [0] * len(upper)
        layers = []
        for k in range(1, len(cells) - mu.bit_count() + 1):
            z = v.copy()
            for a, b in edges:
                z[b] += z[a]
            v = [after-before for after, before in zip(z, v)]
            if k == 1:
                assert all(x == int(i != start) for x, i in zip(v, upper))
            layers.append(v)
            w = (D // k) if k % 2 else -(D // k)
            score = [u + w*x for u, x in zip(score, v)]

        for j, end in enumerate(upper):
            shape = diagrams[end] ^ mu
            s = score[j]
            if not shape:
                assert s == 0
                kind = "empty"
            elif not connected(shape, stride):
                assert s == 0
                kind = "disconnected_zero"
            else:
                kind = "connected_" + ("negative" if s < 0 else "positive" if s > 0 else "zero")
                if best is None or s < best:
                    best, ties = s, 0
                    witness = (parts[end], parts[start], shape,
                               tuple(row[j] for row in layers[:shape.bit_count()]))
                if s == best:
                    ties += 1
                if s < 0:
                    chain = tuple(row[j] for row in layers[:shape.bit_count()])
                    check, A = descent_certificate(shape, stride, chain)
                    assert check == Fraction(s, D)
                    print("NEGATIVE", "lambda", parts[end], "mu", parts[start],
                          "c_1..c_m", chain, "A_0..A_(m-1)", A, "linear", check, flush=True)
            stats[kind] += 1
            if parts[end] and parts[end][0] == n:
                exact_width[kind] += 1

    assert sum(stats.values()) == comb(2*n+1, n)
    lam, mu, shape, chains = witness
    check, A = descent_certificate(shape, stride, chains)
    assert check == Fraction(best, D)
    print("width <=", n, dict(stats), "total", sum(stats.values()))
    print("width = ", n, dict(exact_width), "total", sum(exact_width.values()))
    print("connected minimum", check, "ties", ties, "lambda", lam, "mu", mu,
          "D", D, "scaled minimum", best, "cells", shape.bit_count(),
          "Omega(2)", 2*chains[0] + (chains[1] if len(chains) > 1 else 0),
          "linear extensions", sum(A), "descent check", check, flush=True)
    if n == 9:
        assert check == Fraction(128, 109395)
        assert stats["connected_positive"] == 62230 and stats["disconnected_zero"] == 29636

search(9)
search(10)
```
