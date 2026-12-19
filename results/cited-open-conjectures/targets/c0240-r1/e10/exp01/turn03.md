```python
from collections import Counter
from itertools import combinations, product
from math import comb, factorial
import networkx as nx

def independent(columns):
    sums = {0}
    for v in columns:
        if v in sums:
            return False
        sums |= {s ^ v for s in sums}
    return True

profiles = []
labeled = 0
for g in nx.graph_atlas_g():
    if len(g) != 7 or g.number_of_edges() != 9:
        continue
    aut = sum(1 for _ in nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
    labeled += factorial(7) // aut
    edges = list(map(frozenset, g.edges))
    forced = {a | b for a, b in combinations(edges, 2) if not a & b}
    exchanges = sum(len(a & b) == 3 for a, b in combinations(forced, 2))
    common = len(frozenset.intersection(*forced))
    absent = 7 - len(frozenset.union(*forced))
    # An absent mark must meet every other singleton. Each host through Q
    # contains at most three other marks, and none of its hosts is forced.
    lower = len(forced) + (2 if absent else 0)
    profiles.append((g.name, lower, common, exchanges))
assert labeled == comb(21, 9)
assert min(p[1] for p in profiles) >= 7 and min(p[3] for p in profiles) > 0
print("classes, labeled graphs, minimum shifts, minimum exchange pairs:",
      len(profiles), labeled, min(p[1] for p in profiles), min(p[3] for p in profiles))

# Normalize one forced host to D. Let T={t: Q subset D+t}, A=Q-T,
# and H=Stab(A), of order h. For nonempty Q, Kneser and A subset D
# give |T+H| <= h+4. If h=4, |T|>=7 forces |T+H|=8 and |A|=d,
# so D=A is periodic, inconsistent with the forced one-point exchange.
print("h<=4: multiples of h between 7 and h+4:",
      {h: [v for v in range(7, h+5) if v % h == 0] for h in range(1, 5)})
# For h>=5, T lies in H since 0 belongs to T. Then A=Q+H, and A
# lies in EVERY host through Q. Conversely H subset T, hence H=T.
strata = []
for name, lower, common, _ in profiles:
    for h in range(max(5, lower), 11):
        for a in range(h, 11, h):
            if not 6 <= a <= 6 + common:
                continue
            e, outside = 10-a, 7-(a-6)
            # Each outside mark must meet all others in translates of E=D\A.
            # Its possible nonzero differences belong to (E-E)\{0}.
            strata.append((name, h, a, e, outside, e*(e-1), outside-1 <= e*(e-1)))
print("d=10 all orders (graph,h,|A|,|E|,outside marks,difference cap,passes):", strata)
assert not any(row[-1] for row in strata)

# For arbitrary d>=5, the same reduction leaves e=d-|A|<=4 outside
# the common A. For d=4 start directly with A empty. The exchange
# shift s satisfies |(E+s)\E|=1. Its cycles have exactly one partial
# run of length r; all other occupied cycles are full, of length m=ord(s).
exceptional = []
for e in range(1, 5):
    for m in range(2, e+1):
        q, r = divmod(e, m)
        if q and r:
            exceptional.append((e, m, q, r))
print("non-single-run shapes (e,cycle order,full cycles,partial length):", exceptional)

# For a single run, label each s-cycle by binary columns such that any
# e consecutive columns are independent. Base lengths e,...,2e-1 suffice:
# duplicating the first basis block of e columns increases length by e.
def good_cycle(word, e):
    return all(independent([word[(i+j) % len(word)] for j in range(e)])
               for i in range(len(word)))

for e in range(1, 5):
    first = tuple(1 << j for j in range(e))
    bases = {}
    for m in range(e, 2*e):
        w = next(first + tail for tail in product(range(1, 1 << e), repeat=m-e)
                 if good_cycle(first + tail, e))
        assert good_cycle(first + w, e)
        bases[m] = w
    print("run certificates e =", e, bases)

# Exceptional E is one full cycle plus a singleton in another cycle.
# On the quotient by <s>, the offset between these cycles makes a disjoint
# union of cycles, hence admits a proper three-coloring. Assign a palette
# to each color; every full palette plus any differently colored singleton
# must be independent.
for e, m, q, r in exceptional:
    assert (m, q, r) == (e-1, 1, 1)
    palettes = []
    for normal in (1, 2, 3):
        pool = [v for v in range(1, 1 << e)
                if all(((v & j).bit_count() % 2) == (j != normal) for j in (1, 2, 3))]
        palettes.append(next(c for c in combinations(pool, m) if independent(c)))
    checks = [independent(p + (v,)) for i, p in enumerate(palettes)
              for j, other in enumerate(palettes) if i != j for v in other]
    assert all(checks)
    print("full-cycle-plus-singleton certificate e =", e, palettes, "checks:", len(checks))

print("Every residual host has independent columns. Keeping the A bits and XORing")
print("outside columns separates compatible omissions into at most 2^(|A|+e)=2^d labels.")
```
