```python
from collections import Counter
from itertools import product

V = set(range(16))
A, B, F = set(range(8)), set(range(8, 14)), {14, 15}
orbits = [{i, i+1} for i in range(0, 14, 2)] + [{14}, {15}]
plant = {(0, 8), (1, 9)}
host = {(u, v) for u in V for v in V if u != v
        and (u not in A or v not in B or (u, v) in plant)}

# A shorter independent sieve: use no tree catalogue, arc signing,
# SAT solver, or packing choices for individual witnesses.
# For a tree component with b vertices on one side and t on the other,
# the degree sum gives at least b-t+1 leaves. Thus m+L<=11 implies b<=5.
part_cap = (11-1)//2
profiles = [(p, 16-r-p, r) for r in range(17) for p in range(17-r)
            if max(p, 16-r-p) + 5*r + max(0, 4-r) <= 16+r-2]
assert all(r == 0 for p, q, r in profiles)
print("profiles using at least two heavy components:", profiles)

counts = Counter()
after_local = Counter()
last = []
allowed_parts = {(p, q) for p, q, _ in profiles}
for flags in product((False, True), repeat=9):
    P = set().union(*(s for s, flag in zip(orbits, flags) if flag))
    Q = V-P
    if not {0, 1} <= Q or not {8, 9} <= P or (len(P), len(Q)) not in allowed_parts:
        continue
    for h in range(4+max(len(P), len(Q)), 15):
        # The only possible singleton arc orbit is fixed-to-fixed. It
        # must be heavy, since a fixed low semidegree cannot be odd.
        ff = h % 2
        if ff and len(F & P) != 1:
            continue
        extra = max(len(part) + (0 if ff else len(part & F)) for part in (P, Q))
        for ell in range(4, h-extra+1, 2):
            counts["parity and degree budgets"] += 1
            assert ell == 4
            # The light arcs form a matching: otherwise <=3 vertices
            # cover them, and deleting the cover blocks all P-to-Q paths.
            # In the planted cut W=X intersect P=A intersect P,
            # Z=Y intersect Q=B intersect Q. If both are nonempty,
            # 8 <= |N+(W)|+|N-(Z)| <= |S|+ell = 7.
            if A & P and B & Q:
                continue
            counts["planted pure shore"] += 1
            ordinary = {(u, v) for u, v in host if not {u, v} <= F
                        and ((u in P) == (v in P))}
            # Each low semidegree needs at least three ordinary arcs.
            if any(sum(u == i for u, v in ordinary) < 3 for i in P):
                continue
            if any(sum(v == i for u, v in ordinary) < 3 for i in Q):
                continue
            counts["low-side capacity"] += 1
            after_local[len(P), len(Q), h, len(A & P), len(B & Q)] += 1
            moving_heavy = {(u, v) for u, v in host if u in Q-F and v in P-F}
            # Each fixed point has at most five heavy neighbors: they
            # belong to one side of its component. Overcounting is safe.
            if h > len(moving_heavy) + len(F)*part_cap:
                continue
            counts["fixed-end capacity"] += 1
            # The component containing c is an invariant union of orbits.
            # The other 16-h-1 components each have <=5 of either class.
            others = 16-h-1
            comps = 0
            for mask in range(1 << len(orbits)):
                C = set().union(*(s for i, s in enumerate(orbits) if mask >> i & 1))
                if 14 in C and all(len(C & t) <= part_cap and
                                    len(t-C) <= others*part_cap for t in (P, Q)):
                    comps += 1
            last.append((tuple(sorted(P)), h, ell, comps))
            counts["possible invariant component"] += bool(comps)

print("surviving labelled (P,h,ell) counts:", dict(counts))
print("after low-side capacity (p,q,h,|A intersect P|,|B intersect Q|):",
      sorted(after_local.items()))
print("last cases (P,h,ell,possible component masks for c):", last)
assert counts["possible invariant component"] == 0
```
