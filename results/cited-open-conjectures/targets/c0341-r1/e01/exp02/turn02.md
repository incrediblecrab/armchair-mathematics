```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

def census(n):
    full = (1 << n) - 1
    def mask(vs):
        return sum(1 << i for i in vs)
    def verts(x):
        return tuple(i for i in range(n) if (x >> i) & 1)
    def rot(x, j):
        return ((x << j) | (x >> (n-j))) & full
    H = [mask(T) for d in (3, 4) for T in combinations(range(n), d)]
    H = [h for h in H if not h & (rot(h, 1) | rot(h, 3))]
    V = {h: verts(h) for h in H}
    bit = {h: 1 << i for i, h in enumerate(H)}
    ban = {h: sum(bit[g] for g in H if h & g and (rot(h, 1) | rot(h, n-1)) & g)
           for h in H}
    even = mask(range(0, n, 2))
    mixed = {h for h in H if h & even and h & (full ^ even)}
    # Every mixed neighborhood in this census already witnesses a 7-cycle.
    assert all(h & rot(h, 5) for h in mixed)

    caps = {(h,) for h in H}
    for h in H:
        for i, a in enumerate(V[h]):
            b = V[h][(i+1) % len(V[h])]
            face = mask((a+j) % n for j in range((b-a) % n + 1))
            for g in H:
                if g & face == g and not ban[h] & bit[g]:
                    caps.add(tuple(sorted((h, g))))
    maps = [{h: mask((s*i+j) % n for i in V[h]) for h in H}
            for s in (-1, 1) for j in range(n)]
    def orbit(c):
        return {tuple(sorted(t[h] for h in c)) for t in maps}

    # Normalizing the image of the first edge to 0,1 loses no C7 maps.
    walks = []
    for steps in product((-1, 1), repeat=n-1):
        if (1 + sum(steps)) % 7 == 0:
            row = [0, 1]
            for s in steps[:-1]:
                row.append((row[-1] + s) % 7)
            walks.append(row)
    W = np.array(walks, dtype=int)
    avail = (1 << ((W+1) % 7)) | (1 << ((W-1) % 7))
    ok = {}
    for h in H:
        a = np.bitwise_and.reduce(avail[:, V[h]], axis=1) != 0
        ok[h] = int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")
    capinfo = {c: (sum(bit[h] for h in c), bool(mixed.intersection(c)),
                   ok[c[0]] & ok[c[-1]]) for c in caps}

    hist = Counter()
    groups = Counter()
    sample = {}
    rejected = 0
    seen = set()
    def rank(pair):
        a, b = pair
        return len(a+b), sum(h.bit_count() for h in a+b), a, b
    for a in sorted(caps):
        if a in seen:
            continue
        orb = orbit(a)
        seen.update(orb)
        m = len(orb)
        forbidden = ban[a[0]] | ban[a[-1]]
        _, ma, walks_a = capinfo[a]
        for b, (key, mb, walks_b) in capinfo.items():
            if forbidden & key:
                rejected += m
            elif not (ma or mb):
                hist[Fraction(2)] += m
            elif walks_a & walks_b:
                hist[Fraction(7, 3)] += m
            else:
                # A hub with fewer neighbors can copy any hub whose
                # neighborhood contains its own. This preserves chi_f exactly.
                hs = set(a+b)
                core = tuple(h for h in hs if not any(h != g and h & g == h for g in hs))
                canon = min(orbit(core))
                groups[canon] += m
                if canon not in sample or rank((a, b)) < rank(sample[canon]):
                    sample[canon] = a, b

    states = np.array([s for s in range(full+1) if not s & rot(s, 1)], dtype=int)
    rimrows = [((states >> i) & 1) for i in range(n)]
    hubrows = {h: (states & h) == 0 for h in H}
    def integers(xs):
        fs = [Fraction(float(x)).limit_denominator(100000) for x in xs]
        d = lcm(*(x.denominator for x in fs))
        z = [int(x*d) for x in fs]
        assert min(z) >= 0
        return d, z
    def exact(hs):
        A = np.array(rimrows + [hubrows[h] for h in hs], dtype=int)
        r = linprog(np.ones(len(states)), A_ub=-A, b_ub=-np.ones(len(A)),
                    bounds=(0, None), method="highs")
        assert r.success
        js = np.flatnonzero(r.x > 1e-10)
        D, mult = integers(r.x[js])
        _, w = integers(-r.ineqlin.marginals)
        # Python-integer arithmetic. Each mask includes every available hub.
        for row in A:
            assert sum(v for j, v in zip(js, mult) if row[j]) >= D
        alpha = max(sum(v for v, present in zip(w, col) if present) for col in A.T)
        val = Fraction(sum(mult), D)
        assert val == Fraction(sum(w), alpha)
        return val, (sum(mult), D), [(int(states[j]), v) for j, v in zip(js, mult)], w, alpha

    best = None
    for core, m in groups.items():
        val = exact(core)[0]
        hist[val] += m
        if best is None or val > best[0] or (val == best[0] and rank(sample[core]) < rank(best[1])):
            best = (val, sample[core])
    assert len(seen) == len(caps) and rejected + sum(hist.values()) == len(caps)**2
    print("C", n, "rejected", rejected, "valid", sum(hist.values()),
          "non-C7 reduced LP classes", len(groups),
          "exact chi_f histogram", [(str(v), hist[v]) for v in sorted(hist)], flush=True)
    val, (a, b) = best
    assert val == max(hist)
    v, ab, masses, w, alpha = exact(a+b)
    assert v == val
    print("smallest maximizer by hubs, then spokes:",
          tuple(V[h] for h in a), tuple(V[h] for h in b),
          "separate cap chi_f", str(exact(a)[0]), str(exact(b)[0]),
          "union chi_f", str(v), "coloring (a:b)", ab,
          "rim mask multiplicities", masses, "dual weights", w,
          "alpha_w", alpha, "w(V)", sum(w), flush=True)

for n in (12, 14):
    census(n)
```
