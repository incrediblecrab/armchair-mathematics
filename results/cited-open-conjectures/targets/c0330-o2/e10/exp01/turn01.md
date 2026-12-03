```python
from itertools import combinations, product

# Project each marked repair core onto e(A), retaining the exact value of e(C).
# A has 4 vertices. Eight C representatives suffice: at most 6 path vertices
# and 2 endpoints of the marked edge can be incident to a core edge.
def marked_cores(deficit, cc):
    result = set()
    for na in range(5):
        for apos in combinations(range(6), na):
            ap = set(apos)
            ai, ci = iter(range(4)), iter(range(4, 12))
            path = [next(ai) if j in ap else next(ci) for j in range(6)]
            template = {tuple(sorted((path[j], path[l])))
                        for j in range(6) for l in range(j+2, 6)}
            for lost in combinations(template, deficit):
                repaired = template.difference(lost)
                for mark in combinations(range(12), 2):
                    # Otherwise the selected copy already exists before the repair.
                    if mark in template:
                        continue
                    core = repaired | {mark}
                    if sum(u >= 4 for u, v in core) == cc:
                        result.add(sum(v < 4 for u, v in core))
    return sorted(result)

I = range(5)
core = {(d, c): marked_cores(d, c) for d, c in product(range(2), repeat=2)}
print("Possible e(A) by (core deficit, e(C)):", core)
print("class | E | max IA capacity | min IA | min IA if no forced vertex"
      " | min common edges for x=2,3 | surviving core-size pairs")

# Orient a deficient core, if any, on the B side.
for name in ("zero", "degree", "internal", "cross hole", "core", "C edge"):
    slack = int(name != "zero")
    E = 93 - slack
    cc = int(name == "C edge")
    ab = 16 - int(name == "cross hole")
    deg = [11 - int(name == "degree" and j == 0) for j in I]
    ii = {(0, 1)} if name == "internal" else set()
    di = [sum(j in edge for edge in ii) for j in I]

    # Degree >=10 rules out isolation inside I+A: repairing an incident
    # edge would leave degree >=10-4-1>4. Repairing an internal edge then
    # bounds the original outside degree by 4+4=8.
    lower = [deg[j] - 8 - di[j] for j in I]
    pure = [j for j in I if deg[j] == 11 and di[j] == 0]
    no_forced = sum(lower) + len(pure)  # all pure vertices would need >=4 in A

    # For a pure i with exactly 3 neighbors in A, repair any i-a edge.
    # Eight neighbors are outside I+A, so the new omission must have
    # distance exactly 4 from I+A. At least six neighbors of i must be
    # omitted, all outside I. If x members of I survive, only 4+x slots
    # omit vertices outside I, hence x>=2. Since a survives too, x<=3.
    # The common omission Z contains 5-x members of I and x members of A.
    zmins = []
    for x in (2, 3):
        zmins.append(min(
            sum(u in z and v in z for u, v in ii)
            + sum(max(0, lower[j] - (4-x)) for j in z)
            for z in map(set, combinations(I, 5-x))
        ))

    pairs = list(product(core[0, cc], core[int(name == "core"), cc]))
    caps = []
    survivors = []
    for ea, eb in pairs:
        # Sum of degrees in A = IA + AB + e(A+C) - e(C) + e(A).
        cap = 44 - ab - 11 + cc - ea
        caps.append(cap)
        if cap < sum(lower):
            continue
        # The same distance-four slack identity applies to the new pair:
        # it requires e(Z) <= 93-E, independent of all 31 C-neighborhood types.
        if cap < no_forced and min(zmins) > 93-E:
            continue
        survivors.append((ea, eb))
    print(name, E, max(caps), sum(lower), no_forced, tuple(zmins),
          f"{len(survivors)}/{len(pairs)}", sep=" | ")
    if survivors:
        print("Unresolved projected pairs:", survivors)
```
