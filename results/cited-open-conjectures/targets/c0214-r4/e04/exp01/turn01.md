```python
from math import comb, factorial, lcm
from fractions import Fraction

def descent_check(lam, mu):
    def cells(shape):
        return {(i, j) for i, p in enumerate(shape) for j in range(i, i + p)}

    boxes = sorted(cells(lam) - cells(mu))
    n = len(boxes)
    label = {box: i for i, box in enumerate(boxes)}
    pred = [sum(1 << label[b] for b in ((i-1, j), (i, j-1)) if b in label)
            for i, j in boxes]

    # Pack the descent histogram into digits too large for any carry.
    bits = factorial(n).bit_length() + 1
    layer = {0: {-1: 1}}
    for _ in range(n):
        nxt = {}
        for ideal, endings in layer.items():
            for j, p in enumerate(pred):
                bit = 1 << j
                if ideal & bit or p & ~ideal:
                    continue
                dest = nxt.setdefault(ideal | bit, {})
                val = sum(h << (bits if last > j else 0)
                          for last, h in endings.items())
                dest[j] = dest.get(j, 0) + val
        layer = nxt
    packed = sum(layer[(1 << n) - 1].values())
    digit = (1 << bits) - 1
    h = [(packed >> (d * bits)) & digit for d in range(n)]
    assert packed >> (n * bits) == 0

    # A strict k-step chain cuts an extension into k increasing runs;
    # every descent is a mandatory cut.
    chains = [sum(h[d] * comb(n - 1 - d, k - 1 - d) for d in range(k))
              for k in range(1, n + 1)]
    linear = sum(Fraction((-1)**d * a, n * comb(n-1, d))
                 for d, a in enumerate(h) if a)
    return chains, linear

def exhaust(w):
    count = 1 << w
    half = count >> 1
    stride = w + 1
    parts = [tuple(p for p in range(w, 0, -1) if m & (1 << (p-1)))
             for m in range(count)]
    diagrams = [sum(((1 << p)-1) << (stride*i + i) for i, p in enumerate(s))
                for s in parts]
    sizes = [sum(s) for s in parts]
    maxsize = sizes[-1]
    D = lcm(*range(1, maxsize + 1))
    weights = [0] + [(-1)**(k-1) * (D // k) for k in range(1, maxsize+1)]

    edges = []
    for a, s in enumerate(parts):
        successors = []
        if not (a & 1):
            successors.append(a | 1)
        for p in s:
            if p < w and not (a & (1 << p)):
                successors.append(a + (1 << (p-1)))
        for b in successors:
            cell = diagrams[b] ^ diagrams[a]
            assert cell.bit_count() == 1 and diagrams[b] & cell
            edges.append((cell, a, b))
    edges.sort()  # Row-major cell order is a linear extension.

    # Every occupied row is a segment. A vertical overlap joins two
    # consecutive segments, so components = occupied rows - overlapping pairs.
    ones = sum(1 << (stride*i) for i in range(w))
    guards = ones << w
    def occupied_rows(x):
        return (((x | guards) - ones) & guards).bit_count()

    # Each row of stats is [positive, zero, negative].
    stats = {True: [0, 0, 0], False: [0, 0, 0]}
    best = None
    best_data = None
    ties = 0

    for m, inner in enumerate(diagrams):
        upper = [a for a in range(m, count) if diagrams[a] & inner == inner]
        if len(upper) == 1:
            continue
        assert upper[0] == m
        index = [-1] * count
        for i, a in enumerate(upper):
            index[a] = i
        covers = [(index[a], index[b]) for _, a, b in edges if index[a] >= 0]
        length = len(upper)
        f = [1] + [0] * (length-1)
        sums = [0] * length
        history = []
        for k in range(1, maxsize-sizes[m]+1):
            g = f.copy()
            for a, b in covers:
                g[b] += g[a]
            f = [v-u for v, u in zip(g, f)]
            if k == 1:
                assert f == [0] + [1] * (length-1)
            history.append(f)
            weight = weights[k]
            sums = [s + weight*c for s, c in zip(sums, f)]

        for i, a in enumerate(upper):
            if a < half or a == m:
                continue
            skew = diagrams[a] ^ inner
            components = occupied_rows(skew) - occupied_rows(skew & (skew << stride))
            assert components >= 1
            connected = components == 1
            S = sums[i]
            stats[connected][0 if S > 0 else 1 if S == 0 else 2] += 1
            if not connected:
                assert S == 0, (parts[a], parts[m], S, D)
                continue
            if S < 0:
                n = skew.bit_count()
                c = [v[i] for v in history[:n]]
                dc, coeff = descent_check(parts[a], parts[m])
                assert c == dc and Fraction(S, D) == coeff
                Dn = lcm(*range(1, n+1))
                Sn = sum((-1)**(k-1) * (Dn//k) * v for k, v in enumerate(c, 1))
                assert Fraction(Sn, Dn) == coeff
                print("NEGATIVE", "width", w, "lambda", parts[a], "mu", parts[m],
                      "n", n, "chains", c, "S", Sn, "D", Dn, "linear", coeff,
                      "descent check passed", flush=True)
                return False
            if best is None or S < best:
                best, ties = S, 1
                best_data = (parts[a], parts[m], [v[i] for v in history[:skew.bit_count()]])
            elif S == best:
                ties += 1

    total = sum(map(sum, stats.values()))
    expected = comb(2*w+1, w) - comb(2*w-1, w-1) - half
    assert total == expected, (total, expected)
    lam, mu, c = best_data
    dc, coeff = descent_check(lam, mu)
    assert c == dc and Fraction(best, D) == coeff
    print("EXHAUSTED exact outer width", w, "proper intervals", total,
          "connected (+,0,-)", stats[True], "disconnected (+,0,-)", stats[False],
          "minimum connected linear", coeff, "lambda", lam, "mu", mu,
          "cells", len(c), "minimizers", ties, "descent check passed", flush=True)
    return True

for width in (10, 11):
    if not exhaust(width):
        break
```
