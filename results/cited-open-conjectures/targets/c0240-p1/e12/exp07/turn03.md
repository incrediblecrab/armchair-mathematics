```python
from collections import Counter
from itertools import combinations, product
from math import comb, gcd

def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y - 1) & x

def representatives(q):
    n = 3*q
    units = [u for u in range(n) if gcd(u, n) == 1]
    seen = set()
    for f, g in combinations(range(1, q), 2):
        for a, b in combinations(sorted(set(range(1, q)) - {f, g}), 2):
            for i, j in product(range(3), repeat=2):
                pts = ([0] + [x+h*q for x in (f, g) for h in range(3)]
                       + [a+h*q for h in range(3) if h != i]
                       + [b+h*q for h in range(3) if h != j])
                d = sum(1 << x for x in pts)
                if d in seen:
                    continue
                orbit = {sum(1 << (x*u % n) for x in pts) for u in units}
                seen.update(orbit)
                yield f, g, d, len(orbit)

for q in (9, 15):
    n = 3*q
    mask = (1 << n) - 1
    counts, multi, dimensions = Counter(), Counter(), Counter()
    direct_checks = normalized = 0
    for idx, (f, g, d, mult) in enumerate(representatives(q)):
        normalized += mult
        F, G = [sum(1 << (x+h*q) for h in range(3)) for x in (f, g)]
        ext = mask ^ (F | G)
        blocks = [((d << t) | (d >> (n-t))) & mask for t in range(n)]
        tops = [[v ^ (1 << (x+h*q)) for h in range(3)] + [v]
                for x, v in ((f, F), (g, G))]
        req = [u | v for u, v in product(*tops)]
        parity_indices = ((0, 1, 2), (3,))
        needed = [sum(1 << (4*i+j) for i in parity_indices[p] for j in parity_indices[r])
                  for p, r in product(range(2), repeat=2)]
        covered = {}
        for t in blocks:
            flags = sum(1 << k for k, x in enumerate(req) if not x & ~t)
            if flags:
                for y in subsets(t & ext):
                    covered[y] = covered.get(y, 0) | flags
        # These are all whole V-cosets in K, keyed by exterior and the two parities.
        retained = [{y for y, flags in covered.items() if flags & need == need}
                    for need in needed]
        star = set(subsets(d & ext))
        assert len(star) == 32 and all(star <= c for c in retained)
        counts[sum(map(len, retained))] += 1

        # Independently enumerate K itself on a deterministic sample.
        if idx % 200 == 0:
            K = set().union(*(set(subsets(t)) for t in blocks))
            groups = Counter((x & ext, ((x & F).bit_count()%2)*2 + (x & G).bit_count()%2)
                             for x in K)
            assert {(y, p) for (y, p), k in groups.items() if k == 16} == {
                (y, p) for p, c in enumerate(retained) for y in c}
            direct_checks += 1

        # Only the even-even difference set matters inside each parity class.
        c = retained[0]
        children = set()
        for x in c:
            bits = x
            while bits:
                bit = bits & -bits
                children.add(x ^ bit)
                bits ^= bit
        assert children <= c
        mx = c - children
        placements = Counter(y for m in mx for y in subsets(m))
        assert set(placements) == c
        dimensions[max(m.bit_count() for m in mx)] += 1
        multi[sum(k >= 2 for k in placements.values())] += 1

    assert normalized == 9 * comb(q-1, 2) * comb(q-3, 2)
    print("q", q, "orbits", sum(counts.values()), "normalized", normalized,
          "whole V-cosets in K (min,max)", (min(counts), max(counts)),
          "largest exterior dimension histogram", sorted(dimensions.items()),
          "multiply placed exterior word count histogram", sorted(multi.items()),
          "direct K cross-checks", direct_checks, flush=True)
```
