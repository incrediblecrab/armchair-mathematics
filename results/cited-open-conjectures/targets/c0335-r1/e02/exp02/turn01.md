```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement
from math import sumprod

@cache
def cells(side, profile):
    out = [(side, 0, -1, 1)]  # side, depth, branch type, cell size
    for t, m in sorted(Counter(profile).items()):
        out.append((side, 1, t, m))
        if t:
            out.append((side, 2, t, m*t))
    return tuple(out)

def bounds(pair, k):
    cs = cells(0, pair[0]) + cells(1, pair[1])
    Q = []
    for s, h, t, _ in cs:
        row = []
        for z, j, u, size in cs:
            v = (h + j + (s != z)) * size
            if s == z and h and j and t == u:
                # The path does not go through the endpoint for targets
                # in the source's own branch. Correct the diagonal leaf too.
                v -= 2 * (1 if j == 1 else t)
                if h == j == 2:
                    v -= 2
            row.append(v)
        Q.append(tuple(row))
    x = (1,) * len(Q)
    for _ in range(k):
        x = tuple(sumprod(row, x) for row in Q)
    ratios = [Fraction(sumprod(row, x), xi) for row, xi in zip(Q, x)]
    return min(ratios), max(ratios)

def complete(d, n):
    b = d-1
    extra = n - (d*d+1)
    partial = tuple(sorted(min(b, max(0, extra-i*b)) for i in range(b)))
    return tuple(sorted(((b,)*b, partial)))

scale = 10**9
def outward(lo, hi):
    return (lo.numerator*scale // lo.denominator,
            -((-hi.numerator*scale) // hi.denominator))

for d in (5, 6):
    b = d-1
    orders = range(d*d+2, 2*(1+b+b*b)+1)
    profiles = sorted(a for m in range(1, b+1)
                      for a in combinations_with_replacement(range(b+1), m)
                      if a[-1] > 0)
    size = {a: 1+len(a)+sum(a) for a in profiles}
    full_degree = {a: max(len(a), a[-1]) == b for a in profiles}
    C = {n: complete(d, n) for n in orders}
    cb = {n: bounds(C[n], 48) for n in orders}
    seen_C = Counter()
    rivals = defaultdict(list)

    for a, z in combinations_with_replacement(profiles, 2):
        n = size[a] + size[z]
        if n not in orders or not (full_degree[a] or full_degree[z]):
            continue
        p = (a, z)
        if p == C[n]:
            seen_C[n] += 1
        else:
            lo, hi = bounds(p, 12)
            rivals[n].append((lo, hi, p))
    assert all(seen_C[n] == 1 for n in orders)

    print("degree", d, "positive-height-two profiles", len(profiles),
          "complete trees", len(orders), flush=True)
    total = Counter()
    margins = []
    print("n, rival count, enclosure of smallest rival-minus-C gap (units 1e-9)")
    for n in orders:
        cl, cu = cb[n]
        rows = rivals[n]
        if not rows:
            print(n, 0, "no rival")
            continue
        cutoff = min(hi for lo, hi, p in rows)
        per_n = []
        for lo, hi, p in rows:
            k = 12
            if lo <= cutoff or (lo <= cu and cl <= hi):
                k = 48
                lo, hi = bounds(p, k)
            status = "larger" if cu < lo else "smaller" if hi < cl else "unresolved"
            total[status] += 1
            if status != "larger" and total[status] <= 5:
                print(status, "n", n, "T", p, "C", C[n], "kT", k, "kC", 48,
                      "T exact", (lo, hi), "C exact", (cl, cu))
            rec = (lo-cu, hi-cl, n, p, k)
            per_n.append(rec)
            margins.append(rec)
        print(n, len(rows), outward(min(r[0] for r in per_n),
                                    min(r[1] for r in per_n)))
    best = min(margins, key=lambda r: r[1])
    gl, gu, n, p, k = best
    other = min(r[0] for r in margins if (r[2], r[3]) != (n, p))
    print("comparison counts", dict(total), "closest n", n,
          "T", p, "C", C[n], "kT", k, "kC", 48,
          "T interval", outward(*bounds(p, k)), "C interval", outward(*cb[n]),
          "gap", outward(gl, gu), "all other gaps at least", outward(other, other)[0],
          "(intervals and lower bound in units 1e-9)", flush=True)
```
