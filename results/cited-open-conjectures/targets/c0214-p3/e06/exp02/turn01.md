```python
from fractions import Fraction
from math import comb, factorial

def diagram(parts):
    return {(i, j) for i, length in enumerate(parts)
            for j in range(i, i + length)}

def enlarge(parts, p):
    seed = diagram(parts)
    cells = {(i, j) for i in range(14) for j in range(i, 14)
             if (p[i], p[j]) in seed}
    lengths = tuple(sum(r == i for r, _ in cells) for i in range(14))
    lengths = tuple(x for x in lengths if x)
    assert all(x > y for x, y in zip(lengths, lengths[1:]))
    assert diagram(lengths) == cells
    return lengths, cells

def descents(cells):
    d = len(cells)
    bits = factorial(d).bit_length()  # Each base-2^bits digit is at most d!.
    last_in_row, last_in_col, choices = {}, {}, []
    for label, (r, c) in enumerate(sorted(cells)):
        bit = 1 << label
        pred = last_in_row.get(r, 0) | last_in_col.get(c, 0)
        choices.append((bit, pred, r))
        last_in_row[r] = last_in_col[c] = bit

    layer = {0: {-1: 1}}
    for _ in range(d):
        nxt = {}
        for mask, ends in layer.items():
            total = sum(ends.values())
            for bit, pred, r in choices:
                if mask & bit or mask & pred != pred:
                    continue
                higher = sum(v for last, v in ends.items() if last > r)
                dest = nxt.setdefault(mask | bit, {})
                assert r not in dest  # The last cell in a specified row is unique.
                dest[r] = total - higher + (higher << bits)
        layer = nxt
    packed = sum(layer[(1 << d) - 1].values())
    assert packed >> (bits * d) == 0
    return [(packed >> (bits * k)) & ((1 << bits) - 1) for k in range(d)]

def proper_chains(lam, mu):
    lo = mu + (0,) * (len(lam) - len(mu))
    states = []
    def visit(prefix, cap):
        r = len(prefix)
        if r == len(lam):
            states.append(prefix)
            return
        for x in range(lo[r], min(lam[r], cap) + 1):
            visit(prefix + (x,), max(0, x - 1))
    visit((), lam[0])
    idx = {s: i for i, s in enumerate(states)}
    edges = {}
    for i, s in enumerate(states):
        for r, x in enumerate(s):
            if x < lam[r] and (r == 0 or x + 1 < s[r - 1]):
                v = s[:r] + (x + 1,) + s[r + 1:]
                edges.setdefault((r, r + x), []).append((i, idx[v]))
    # Every inclusion has exactly one path adding its cells in row-major order.
    sweep = [edge for cell in sorted(edges) for edge in edges[cell]]
    f = [0] * len(states)
    f[idx[lo]] = 1
    C = [0]
    for _ in range(sum(lam) - sum(mu)):
        z = f.copy()
        for i, j in sweep:
            z[j] += z[i]
        f = [b - a for a, b in zip(f, z)]  # One proper inclusion.
        C.append(f[idx[lam]])
    return C

def monomial_numerators(C):
    d = len(C) - 1
    scale = factorial(d)
    out, falling = [0] * (d + 1), [1]
    for j in range(1, d + 1):
        falling = ([0] + falling)
        for i in range(j):
            falling[i] -= (j - 1) * falling[i + 1]
        weight = C[j] * (scale // factorial(j))
        for i, v in enumerate(falling):
            out[i] += weight * v
    return out, scale

def test(src, dst):
    sizes = [2] * 7
    if src:
        sizes[src - 1] -= 1
        sizes[dst - 1] += 1
    p = [i for i, n in enumerate(sizes) for _ in range(n)]
    assert enlarge((7, 6, 5, 4, 3, 2, 1), p)[0] == tuple(range(14, 0, -1))
    lam, outer = enlarge((7, 6, 4, 3, 1), p)
    mu, inner = enlarge((4, 2), p)
    assert inner <= outer
    d = len(outer - inner)
    A = descents(outer - inner)
    C = proper_chains(lam, mu)
    assert A[0] == C[1] == 1
    assert all(C[j] == sum(A[k] * comb(d - 1 - k, j - 1 - k)
                           for k in range(j)) for j in range(1, d + 1))
    terms = [Fraction(a, comb(d - 1, k)) for k, a in enumerate(A)]
    E, O = sum(terms[::2]), sum(terms[1::2])
    slope = (E - O) / d
    assert slope == sum(Fraction((-1)**(j - 1) * C[j], j)
                        for j in range(1, d + 1))
    coeff, scale = monomial_numerators(C)
    assert coeff[0] == 0 and Fraction(coeff[1], scale) == slope
    assert sum(coeff) == scale  # Exactly one filling with one available value.
    bad = [(i, Fraction(v, scale)) for i, v in enumerate(coeff) if v < 0]
    if bad:
        print("COUNTEREXAMPLE", sizes, lam, mu, "negative coefficients", bad,
              "A", A, "C", C, flush=True)
    return dict(d=d, gap=1 - O/E, slope=slope, lam=lam, mu=mu,
                positives=sum(v > 0 for v in coeff[1:]))

pairs = [(i, j) for i in (3, 4, 5) for j in (1, 2, 6, 7)]
cases = [(0, 0)] + [k for i, j in pairs for k in ((i, j), (j, i))]
results = {}
for key in cases:
    s = results[key] = test(*key)
    print(key, "d", s["d"], "slope", s["slope"],
          "1-O/E", f'{float(s["gap"]):.6e}', flush=True)

control = results[0, 0]["gap"]
print("Pair comparisons, largest O/E first (exact ordering; (0,0) = uniform):")
for i, j in pairs:
    keys = [(i, j), (j, i), (0, 0)]
    print((i, j), sorted(keys, key=lambda k: results[k]["gap"]),
          "distinct ratios", len({results[k]["gap"] for k in keys}))
for name, field in [("closest to crossing", "gap"), ("least slope", "slope")]:
    m = min(s[field] for s in results.values())
    for key, s in results.items():
        if s[field] == m:
            print(name, key, s)
print("uniform", results[0, 0])
print("transfers closer than uniform",
      sum(results[k]["gap"] < control for k in cases[1:]), "/ 24")
print("positive nonconstant coefficients", sum(s["positives"] for s in results.values()),
      "out of", sum(s["d"] for s in results.values()))
```
