```python
from itertools import combinations, combinations_with_replacement
from collections import Counter

# Local-template output from turn 1, projected to (|F|, number of
# companions). Every companion sees all of F in H and also sees t.
ordinary = {2: {(4, 6), (6, 4)}, 3: {(4, 6)}}
special = {2: {(4, 6), (4, 5), (4, 4), (6, 4), (6, 3)},
           3: {(4, 6), (4, 5), (6, 3)}}
# A special target sees row 0. The root leaves these outsider capacities
# at the eight W rows, before any optional internal edges are added.
cap = (1, 7, 6, 6, 6, 6, 6, 6)
assert sum(cap) == 44

packs = [(F, s) for F in range(256) for f, s in ordinary[2]
         if F.bit_count() == f and all(cap[i] >= s for i in range(8) if F >> i & 1)]
print("ordinary (F, companion-count) packs by type:",
      sorted(Counter((F.bit_count(), s) for F, s in packs).items()))

# Check every ordered pair of packs, including all possible overlaps of
# their companion sets. A shared companion needs the UNION of the rows.
compatible = Counter()
for F, s in packs:
    for K, u in packs:
        for j in range(max(0, s+u-14), min(s, u)+1):
            required = (2 * (14-s-u+j) + (s-j)*F.bit_count()
                        + (u-j)*K.bit_count() + j*(F|K).bit_count())
            if required > 44:
                continue
            if any(s*((F >> i) & 1) + u*((K >> i) & 1)
                   - j*(((F & K) >> i) & 1) > cap[i] for i in range(8)):
                continue
            compatible[F.bit_count(), K.bit_count(), j, F == K] += 1
            assert F == K and j == s == u
print("pair trace (row counts, companion overlap, equal row mask):",
      sorted(compatible.items()))

# Hence all ordinary low targets must use one and the same pack AND
# the identical companion vertices. Enumerate outsider contact sizes
# modulo outsider permutations, relaxing all unneeded row identities.
profiles = before_special = after_special = 0
trace = Counter()
for hs in combinations_with_replacement(range(2, 9), 14):
    if sum(hs) > 44:
        continue
    profiles += 1
    low = tuple(h for h in hs if h <= 3)
    assert len(low) >= 6
    for exc in {None, *low}:  # at most one low target can see row 0
        generic = list(low)
        if exc is not None:
            generic.remove(exc)
        m = len(generic)
        for f, s in set.intersection(*(ordinary[h] for h in generic)):
            eligible = [h for h in hs if h >= f]
            for pack in set(combinations(eligible, s)):
                if any(h + m > 9 for h in pack):
                    continue
                before_special += 1
                rest = list(hs)
                for h in pack:
                    rest.remove(h)
                options = special[exc] if exc is not None else set()
                # To serve the special target, a companion must have
                # enough W contacts AND one unused outsider degree.
                available = {g: sum(h >= g and h + m + 1 <= 9 for h in pack)
                                + sum(h >= g and h + 1 <= 9 for h in rest)
                             for g, _ in options}
                trace[hs, exc, (f, s), m, pack, tuple(sorted(available.items()))] += 1
                if exc is None or any(available[g] >= u for g, u in options):
                    after_special += 1
print("degree profiles:", profiles, "branches after all ordinary witnesses:",
      before_special, "after special witness:", after_special)
for key, count in sorted(trace.items()):
    print("surviving ordinary branch (profile, special size, pack type,"
          " ordinary targets, companion sizes, available by needed row count):",
          key, "multiplicity", count)
assert after_special == 0
```
