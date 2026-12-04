```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import gzip
import json
import math
import tempfile

out = Path(tempfile.mkdtemp(prefix="mc3-ap14-pentagon-"))
records = []
stats = {}
dihedral = [tuple((b + sign*i) % 5 for i in range(5))
            for sign in (-1, 1) for b in range(5)]

for z, t in [(0, 1), (1, 0), (0, 2), (1, 1), (0, 3)]:
    q = z + t
    D = 2*z + t - 1
    pairs = list(combinations(range(q), 2))
    transforms = list(product(dihedral, permutations(range(q))))
    seen = set()
    tally = Counter()

    for single in combinations_with_replacement(range(5), t):
        a = (-1,)*z + single
        for units in combinations_with_replacement(range(5), D):
            d = tuple(units.count(i) for i in range(5))
            h = tuple(13 - d[i] - a.count(i) for i in range(5))
            s = tuple(33-q-h[(i-2)%5]-h[(i+2)%5] for i in range(5))
            assert sum(s) == 33-q and all(s[(i-1)%5]+s[(i+1)%5] == h[i] for i in range(5))
            if min(s) < 1:
                continue
            base = sum(s[i]*s[(i+1)%5] for i in range(5))

            for em in range(1 << len(pairs)):
                edges = [p for j, p in enumerate(pairs) if em >> j & 1]
                if any(a[x] == a[y] != -1 for x, y in edges) or len(edges) == 3:
                    continue
                tag = (a, d, tuple(edges))
                if tag in seen:
                    continue
                for f, perm in transforms:
                    aa = [0]*q
                    dd = [0]*5
                    for x in range(q):
                        aa[perm[x]] = -1 if a[x] < 0 else f[a[x]]
                    for i in range(5):
                        dd[f[i]] = d[i]
                    ee = tuple(sorted(tuple(sorted((perm[x], perm[y]))) for x, y in edges))
                    seen.add((tuple(aa), tuple(dd), ee))
                tally["anchor_configurations"] += 1

                # At least 210 red edges: even with all exceptional degrees
                # equal to 13, only this many ordinary edges may be lost.
                budget = base + 13*q - len(edges) - 210
                if budget < 0:
                    continue
                masks = []
                for i in range(5):
                    masks.append([m for m in range(1 << q)
                                  if all(not (m >> x & 1 and m >> y & 1) for x, y in edges)
                                  and all(a[x] not in ((i-1)%5, (i+1)%5)
                                          for x in range(q) if m >> x & 1)])
                profiles = []
                for x in range(q):
                    dx = sum(x in e for e in edges)
                    friend_anchors = {a[y] for y in range(q) if tuple(sorted((x, y))) in edges}
                    anchor_bit = [int(a[x] == i) for i in range(5)]
                    cap = [[max((m.bit_count() for m in masks[i] if (m >> x & 1) == b),
                                default=-1) for b in (0, 1)] for i in range(5)]
                    ranges = [range(anchor_bit[i], (s[i]-1 if cap[i][1] >= 0 else 0)
                                    + anchor_bit[i]+1) for i in range(5)]
                    ok = []
                    for m in product(*ranges):
                        delta = 13 - dx - sum(m)
                        if not 0 <= delta <= 9-D:
                            continue
                        losses = [m[i]*m[(i+1)%5] for i in range(5)]
                        if sum(losses) + delta > budget:
                            continue
                        near = [m[(i-1)%5]+m[(i+1)%5] for i in range(5)]
                        # x plus its nonneighbors in the two independent types
                        # adjacent to i is independent. A missing x--p_i also
                        # needs a common neighbor for maximality.
                        if any(h[i]-near[i]+1 > 13 or
                               (a[x] != i and not near[i] and i not in friend_anchors)
                               for i in range(5)):
                            continue
                        lb = D + delta
                        for i in range(5):
                            yes = m[i]-anchor_bit[i]
                            no = s[i]-1-yes
                            lb += yes*max(0, 13-h[i]+near[i]-cap[i][1])
                            lb += no*max(0, 13-h[i]-cap[i][0])
                        if lb <= 9:
                            ok.append(m)
                    if not ok:
                        break
                    profiles.append(ok)
                if len(profiles) != q:
                    continue
                tally["surviving_configurations"] += 1
                tally["marginal_products_before_joint_pruning"] += math.prod(map(len, profiles))
                records.append(dict(a=a, d=d, s=s, edges=edges, profiles=profiles))
    stats[f"zero={z},single={t}"] = dict(tally)

with gzip.open(out/"marginals.json.gz", "wt", encoding="ascii") as f:
    json.dump(records, f, separators=(",", ":"))
print("work directory:", out)
print(json.dumps(stats, indent=2))
print("records:", len(records), "largest marginal product:",
      max((math.prod(map(len, r["profiles"])) for r in records), default=0))
```
