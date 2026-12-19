```python
from collections import Counter
from itertools import combinations

# Core-independent check of the same rooted hypothesis. Name the B columns
# after choosing one partnered pair P,Q; no fixed core symmetry is assumed.
B = range(15)
bit = [1 << b for b in B]
masks = range(1 << 15)
rows8 = [m for m in masks if m.bit_count() == 8]
core_neighborhoods = [m for m in masks if m.bit_count() <= 5]

for s in range(8):
    # Each column has four rows. P has 7*3 total intersections with other
    # rows; each of its six nonpartners needs >=3 in B in addition to v.
    if s + 6*3 > 7*3:
        print("partner overlap", s, "excluded by row-intersection budget")
        continue
    P = sum(bit[:7])
    Q = sum(bit[:s] + bit[7:14-s])
    assert P.bit_count() == Q.bit_count() == 7 and (P & Q).bit_count() == s
    I = [b for b in B if P & Q & bit[b]]
    outside = [b for b in B if not (P | Q) & bit[b]]
    # A column outside both gets no partner help from either row.
    possible = {b: [m for m in core_neighborhoods if not m & bit[b]
                    and (m & P).bit_count() >= 4 and (m & Q).bit_count() >= 4]
                for b in outside}
    print("partner overlap", s, "possible core neighborhoods per outside column",
          [len(possible[b]) for b in outside])
    if not all(possible.values()):
        continue

    # For one isolated row, reserve >=3 intersections for each of the
    # other five nonpartners of P (and separately of Q).
    upper = 7*3 - s - 5*3
    single = [r for r in rows8
              if all(3 <= (r & p).bit_count() <= upper for p in (P, Q))
              and all(r & bit[b] or any((r & m).bit_count() >= 4 for m in possible[b])
                      for b in outside)]
    print("isolated masks by size of intersection with P&Q:",
          dict(Counter((r & P & Q).bit_count() for r in single)))

    # Count ordered isolated-row prefixes, enforcing ONLY the capacities
    # of the intersection columns. Repeated row masks are allowed.
    profiles = Counter(tuple(int(bool(r & bit[b])) for b in I) for r in single)
    states = Counter({(0,)*s: 1})
    counts = []
    for _ in range(4):
        nxt = Counter()
        for u, nu in states.items():
            for z, nz in profiles.items():
                t = tuple(a+b for a, b in zip(u, z))
                if all(d <= 2 for d in t):  # P,Q already use two slots
                    nxt[t] += nu*nz
        states = nxt
        counts.append(sum(states.values()))
    print("ordered prefix counts (lengths 1 through 4):", counts)
```
