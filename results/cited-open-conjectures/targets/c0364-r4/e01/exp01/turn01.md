```python
from collections import Counter
from functools import cache
from itertools import product

@cache
def h_product(parts):
    """Schur coefficients of a product of h's, keeping at most three rows."""
    if not parts:
        return {(0, 0, 0): 1}
    d = parts[-1]
    out = Counter()
    for (a, b, c), n in h_product(parts[:-1]).items():
        for z in range(min(d, b - c) + 1):
            for y in range(min(d - z, a - b) + 1):
                out[a + d - y - z, b + y, c + z] += n
    return out

def ribbon(w):
    # Ribbon Jacobi-Trudi determinant: merge adjacent parts at uncut gaps.
    out = Counter()
    for mask in range(1 << (len(w) - 1)):
        blocks = [w[0]]
        for j, d in enumerate(w[1:]):
            if mask & (1 << j):
                blocks.append(d)
            else:
                blocks[-1] += d
        sign = (-1) ** (len(w) - len(blocks))
        for mu, n in h_product(tuple(sorted(blocks))).items():
            out[mu] += sign * n
    assert all(n >= 0 for n in out.values())
    return out

def lr(w, mu, M):
    W = tuple(M * d for d in w)
    A, B, C = (M * t for t in mu)
    r = len(w)
    # Individual row capacities. In the last row, reading all its threes
    # precedes its twos, and reading all its twos precedes its ones.
    caps = []
    for i, d in enumerate(W):
        x = d if i == 0 else d - M
        y = 0 if i == 0 else d
        z = 0 if i < 2 else d - (M if i < r - 1 else 0)
        if i == r - 1:
            x, y = min(x, A - B), min(y, B - C)
        caps.append((x, y, z))
    suffix = [(0, 0, 0)] * (r + 1)
    for i in reversed(range(r)):
        suffix[i] = tuple(a + b for a, b in zip(caps[i], suffix[i + 1]))

    @cache
    def visit(i, a, b, c, u):
        # a,b,c remain unused; u counts ones in the upper overlap.
        if i == r:
            return int((a, b, c) == (0, 0, 0))
        d = W[i]
        fx, fy, fz = suffix[i + 1]
        cx, cy, cz = caps[i]
        xmin, xmax = max(0, a - fx), min(a, cx)
        # Within this row the reading word is 3^z 2^y 1^x.
        ymin, ymax = max(0, b - fy), min(b, cy, (A - a) - (B - b))
        # Column strictness: no lower overlapping ones; every upper
        # overlapping two needs a three below; no upper overlapping threes.
        zmin = max(0, c - fz, M - u, d - xmax - ymax)
        zmax = min(c, cz, (B - b) - (C - c), d - xmin - ymin)
        n = 0
        for z in range(zmin, zmax + 1):
            for y in range(max(ymin, d - z - xmax),
                           min(ymax, d - z - xmin) + 1):
                x = d - y - z
                n += visit(i + 1, a - x, b - y, c - z, min(M, x))
        return n

    n = visit(0, A, B, C, M)
    visit.cache_clear()
    return n

def partitions3(n):
    for c in range(1, n // 3 + 1):
        for b in range(c, (n - c) // 2 + 1):
            yield n - b - c, b, c

def boundaries(w):
    lam = [0] * len(w)
    for i in reversed(range(len(w) - 1)):
        lam[i] = lam[i + 1] + w[i + 1] - 1
    return tuple(lam), tuple(a + d for a, d in zip(lam, w))

seed_w, seed_mu = (2,) * 4, (4, 2, 2)
seed = tuple(lr(seed_w, seed_mu, M) for M in range(1, 5))
assert ribbon(seed_w)[seed_mu] == 3 and seed == (3, 6, 10, 15)
print("seed:", boundaries(seed_w), seed_mu, seed, flush=True)

allowed = {(3, 5, 7, 9), (3, 6, 10, 15)}
for r in (4, 5, 6):
    screened = hits = 0
    profiles, examples = Counter(), {}
    for w in product((2, 3, 4), repeat=r):
        coeff = ribbon(w)
        for mu in partitions3(sum(w)):
            screened += 1
            if coeff[mu] != 3:
                continue
            hits += 1
            counts = tuple(lr(w, mu, M) for M in range(1, 5))
            assert counts[0] == 3, (w, mu, counts)
            profiles[counts] += 1
            examples.setdefault(counts, (w, mu))
            if counts not in allowed and profiles[counts] == 1:
                print("ANOMALY: widths, (lambda,nu), mu, counts:",
                      w, boundaries(w), mu, counts, flush=True)
    print("rows, ribbons, screened, hits:", r, 3**r, screened, hits,
          "profiles:", dict(profiles), "examples:", examples, flush=True)
```
