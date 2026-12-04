```python
from itertools import combinations
from collections import Counter
from math import comb

ds = (8, 9)
need = {}
for d in ds:
    m = d + 4
    sat_path = m - m // 10
    Dmin = comb(m, 2) - sat_path + 1
    # 2D = 2*C(d+1,2) + 2h + 3d - vacancies - E.
    need[d] = 2 * (Dmin - comb(d + 1, 2)) - 3*d
    print("m,d,sat_path,Dmin,required_score:", m, d, sat_path, Dmin, need[d])
    # R <= Delta(F) = d. A screening clique using rows cannot use the root.
    print("high R: (R, clique lower bound on E, budget upper bound on E)",
          [(R, (R-2)*(R-5), 3*R-need[d]) for R in range(6, d+1)])

# T = {0,1,2} is a named cover. Every nonisolated outside column has
# exactly one of seven neighborhood types; outside columns are independent.
def outside_types(mask, capacity, prefix=()):
    if mask == 8:
        yield prefix
        return
    I = [i for i in range(3) if mask & (1 << i)]
    for count in range(1 + min(capacity[i] for i in I)):
        left = tuple(capacity[i] - (count if i in I else 0) for i in range(3))
        yield from outside_types(mask + 1, left, prefix + (mask,) * count)

def cover_union_intersection(n, edge_bits):
    union, inter = 0, (1 << n) - 1
    for a, b, c in combinations(range(n), 3):
        cover = (1 << a) | (1 << b) | (1 << c)
        if all(cover & e for e in edge_bits):
            union |= cover
            inter &= cover
    assert union & 7 == 7  # T itself is a cover.
    return union, inter

stats = {d: Counter() for d in ds}
triples = {d: Counter() for d in ds}
scores = {d: Counter() for d in ds}
exceptions = {}
profiles = reduced = 0
global_max = -1
pairs = list(combinations(range(3), 2))

for pattern in range(8):
    inside = [e for j, e in enumerate(pairs) if pattern & (1 << j)]
    cap = tuple(5 - sum(i in e for e in inside) for i in range(3))
    for types in outside_types(1, cap):
        p = len(types)
        edges = inside + [(i, 3+j) for j, mask in enumerate(types)
                          for i in range(3) if mask & (1 << i)]
        bits = [(1 << a) | (1 << b) for a, b in edges]
        r = tuple(sum(i in e for e in edges) for i in range(3))
        w = tuple(v if v > 3 else 2*v for v in r)
        initial = sum(w) - 2*len(inside)

        # s=p+z >= 4. For z>0, one representative covers all admissible
        # positive paddings: omitting a named vertex is possible iff a
        # cover of size <=3 omitting it exists, and an isolate can enter
        # a three-cover iff the nonisolated graph has a cover of size <=2.
        for z in ((0, 1) if p >= 4 else (4-p,)):
            ncol = 3 + p + z
            union, mandatory = cover_union_intersection(ncol, bits)
            incident = 0
            for e in bits:
                incident |= e
            viable = (incident | union) == (1 << ncol) - 1
            charge = sum(r[i] for i in range(3) if mandatory & (1 << i))
            exact = 2*len(edges) - charge
            extra3 = any(r[i] == 3 and mandatory & (1 << i) for i in range(3))
            profiles += 1
            if viable:
                reduced += 1
                global_max = max(global_max, exact)
            for d in ds:
                if initial < need[d]:
                    continue
                stats[d]["heavy_only_pass"] += 1
                if not viable:
                    stats[d]["unmaskable_isolate"] += 1
                    continue
                key = (tuple(sorted(w, reverse=True)), len(inside))
                triples[d][key] += 1
                scores[d][exact] += 1
                stats[d]["extra_mandatory_degree_3"] += int(extra3)
                stats[d]["full_charge_pass"] += int(exact >= need[d])
                if not extra3 or exact >= need[d]:
                    exceptions.setdefault(d, (inside, types, z, r, mandatory, exact))

print("R<=5: named-cover profile classes, reduced classes, max reduced score:",
      profiles, reduced, global_max)
for d in ds:
    print("d =", d, dict(sorted(stats[d].items())))
    print("  reduced heavy-only passes by (weight triple, internal edges):",
          sorted(triples[d].items()))
    print("  same passes by fully charged score:", sorted(scores[d].items()))
print("first exceptions, if any:", exceptions)
```
