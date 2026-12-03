```python
from fractions import Fraction
from math import lcm

def search(n):
    w = n + 1  # one padding bit per row prevents horizontal wraparound
    H = n * (n + 1) // 2
    D = lcm(*range(1, H + 1))
    parts = [tuple(j for j in range(n, 0, -1) if m & (1 << (j - 1)))
             for m in range(1 << n)]
    ideals = [sum(((1 << a) - 1) << (i * w + i) for i, a in enumerate(p))
              for p in parts]
    index = {s: i for i, s in enumerate(ideals)}
    diag = sum(1 << (i * w + i) for i in range(n))
    M = len(ideals)

    # In row-major cell order, each interval has exactly one sorted
    # saturated chain. Its successive additions implement the zeta transform.
    layers = []
    for i in range(n):
        for j in range(i, n):
            bit = 1 << (i * w + j)
            layers.append([(index[s ^ bit], b) for b, s in enumerate(ideals)
                           if s & bit and (s ^ bit) in index])

    def times_N(f):
        g = f.copy()
        for edges in layers:
            for a, b in edges:
                g[b] += g[a]
        return [v - u for v, u in zip(g, f)]

    def certificate(a, b):
        size = (ideals[b] ^ ideals[a]).bit_count()
        f = [0] * M
        f[a] = 1
        counts = []
        for k in range(1, size + 1):
            f = times_N(f)
            counts.append(f[b])
        linear = sum(Fraction(c if k % 2 else -c, k)
                     for k, c in enumerate(counts, 1))
        return counts, linear

    def geometry(s):
        h, v = s & (s >> 1), s & (s >> w)
        squares = h & (h >> w)
        covered = not ((h & ~(squares | (squares << w))) |
                       (v & ~(squares | (squares << 1))))
        minima = (s & ~((s << 1) | (s << w))).bit_count()
        maxima = (s & ~((s >> 1) | (s >> w))).bit_count()
        seen = s & -s
        while True:
            new = seen | (s & ((seen >> 1) | (seen << 1) |
                               (seen >> w) | (seen << w)))
            if new == seen:
                break
            seen = new
        return seen == s, (s & diag).bit_count(), minima, maxima, covered

    groups = {name: [0, 0, 0] for name in
              ("proper", "connected", "compact_diag>=2", "compact_diag>=3")}
    least_positive = {}
    negative = None
    seed = parts.index((4, 2, 1)), parts.index((8, 7, 5, 4, 3, 2))
    seed_value = None
    for a, A in enumerate(ideals):
        f = [0] * M
        f[a] = 1
        scaled = [0] * M
        for k in range(1, H - A.bit_count() + 1):
            f = times_N(f)
            if k == 1:
                assert all(x == int(A != B and (A & B) == A)
                           for x, B in zip(f, ideals))
            c = D // k if k % 2 else -(D // k)
            scaled = [v + c * x for v, x in zip(scaled, f)]
        for b, (B, val) in enumerate(zip(ideals, scaled)):
            if (A & B) != A or A == B:
                assert val == 0
                continue
            s = A ^ B
            connected, diagonal, lo, hi, covered = geometry(s)
            names = ["proper"]
            if connected:
                names.append("connected")
                if lo >= 2 and hi >= 2 and covered:
                    names += [f"compact_diag>={d}" for d in (2, 3) if diagonal >= d]
            for name in names:
                groups[name][0 if val < 0 else 1 if val == 0 else 2] += 1
                if val > 0 and (name not in least_positive or val < least_positive[name][0]):
                    least_positive[name] = (val, a, b)
            if val < 0:
                item = (s.bit_count(), a, b, val)
                if negative is None or item < negative:
                    negative = item
            if (a, b) == seed:
                seed_value = Fraction(val, D)

    print("n =", n, "partitions =", M, "common denominator =", D)
    for name, tally in groups.items():
        print(name, "(negative, zero, positive) =", tuple(tally))
        if name in least_positive:
            val, a, b = least_positive[name]
            print("  least positive =", Fraction(val, D), "mu =", parts[a], "lambda =", parts[b])
    a, b = seed
    counts, value = certificate(a, b)
    assert value == seed_value
    print("seed geometry (connected, diagonal, minima, maxima, square-covered) =",
          geometry(ideals[b] ^ ideals[a]))
    print("seed [t] =", value, "N^k for k=1,...,area =", counts)
    if negative is not None:
        size, a, b, val = negative
        counts, value = certificate(a, b)
        assert value == Fraction(val, D) < 0
        print("COUNTEREXAMPLE: mu =", parts[a], "lambda =", parts[b], "area =", size,
              "[t] =", value, "N^k for k=1,...,area =", counts)
    else:
        print("Entire matrix log is entrywise nonnegative.")
    print(flush=True)

for n in (8, 9):
    search(n)
```
