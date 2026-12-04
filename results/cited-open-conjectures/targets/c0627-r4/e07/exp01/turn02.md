```python
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
import csv
import json
import tempfile
import numpy as np

path = Path("w15-census-onmqnqx5/retained.tsv")
if not path.is_file():
    path = Path("/home/runner/work/_temp/w/w15-census-onmqnqx5/retained.tsv")
if not path.is_file():
    print("The prior retained.tsv is unavailable; the retained orbit representatives must be regenerated.")
else:
    powers = np.array([1, 3, 9, 27], dtype=np.int16)
    digits = (np.arange(81, dtype=np.int16)[:, None] // powers) % 3

    @lru_cache(None)
    def six_vectors(h):
        rows = []
        for nd in range(4):
            for doubled in combinations(range(h), nd):
                remaining = [i for i in range(h) if i not in doubled]
                for singles in combinations(remaining, 6 - 2*nd):
                    row = [0]*h
                    for i in doubled:
                        row[i] = 2
                    for i in singles:
                        row[i] = 1
                    rows.append(row)
        return np.array(rows, dtype=np.int16)

    @lru_cache(None)
    def geometry(points):
        a = digits[list(points)]
        E = six_vectors(len(points))
        sums = E @ a
        take = np.all(sums % 3 == 0, axis=1)
        pairs = defaultdict(list)
        parallelograms = []
        for i, j in combinations(range(len(points)), 2):
            v = int(((a[i] + a[j]) % 3) @ powers)
            mask = (1 << i) | (1 << j)
            for other in pairs[v]:
                assert not (other & mask)
                parallelograms.append((other | mask, v))
            pairs[v].append(mask)
        return E[take], sums[take] // 3, parallelograms

    def solve(E, Y):
        # Four right-hand sides, one per coordinate of the carrier lifts.
        h = E.shape[1]
        M = np.column_stack((E, Y)) % 3
        pivots = []
        for col in range(h):
            r = len(pivots)
            nz = np.flatnonzero(M[r:, col])
            if not len(nz):
                continue
            j = r + int(nz[0])
            M[[r, j]] = M[[j, r]]
            M[r] = (M[r] * M[r, col]) % 3
            coeff = M[:, col].copy()
            coeff[r] = 0
            M[:] = (M - coeff[:, None] * M[r]) % 3
            pivots.append(col)
        r = len(pivots)
        assert not np.any(M[r:, :h])
        if np.any(M[r:, h:]):
            return None
        B = np.zeros((h, 4), dtype=np.int16)
        B[pivots] = M[:r, h:]
        assert np.all((E @ B - Y) % 3 == 0)
        return B

    def integers(field):
        return tuple(int(x) for x in field.split(",") if x)

    stats = defaultdict(Counter)
    examples = []
    with path.open() as f, tempfile.NamedTemporaryFile(
        mode="w", dir=path.parent, prefix="carrier-survivors-", suffix=".jsonl", delete=False
    ) as out:
        survivor_file = out.name
        for row in csv.DictReader(f, delimiter="\t"):
            h, mult = int(row["h"]), int(row["orbit_size"])
            p = integers(row["points"])
            hole, = integers(row["ten_holes"])
            expected = integers(row["six_by_defect"])
            E, carry, parallelograms = geometry(p)
            wanted = (-digits[hole]) % 3
            wanted_code = int(wanted @ powers)
            s = stats[h]
            s["weighted_orbits"] += 1
            for bad in range(h):
                take = E[:, bad] <= 1
                F, C = E[take], carry[take]
                exponents = (F == 1).sum(axis=1) - (F[:, bad] == 1)
                assert int(np.sum(1 << exponents)) == expected[bad] > 0

                # Both orientations of an intact parallelogram cannot hit
                # the same exceptional carry unless its pair sum is wanted.
                simple = any(not (mask & (1 << bad)) and v != wanted_code
                             for mask, v in parallelograms)
                # With g_i = a_i + 3 B_i, every six-pattern fails precisely
                # when C + F B = -hole for every row, simultaneously.
                B = solve(F, (wanted - C) % 3)
                assert not (simple and B is not None)
                tag = "parallelogram" if simple else "linear_only" if B is None else "survives"
                s[tag + "_rep_defects"] += 1
                s[tag + "_label_defects"] += mult
                if B is not None:
                    lifts = digits[list(p)] + 3*B
                    assert np.all((F @ lifts - 3*wanted) % 9 == 0)
                    rec = dict(h=h, points=p, doubled_mask=int(row["doubled_mask"]),
                               bad=bad, hole=hole, orbit_size=mult, lifts=lifts.tolist())
                    out.write(json.dumps(rec) + "\n")
                    if len(examples) < 3:
                        examples.append(rec)
    assert sum(s["weighted_orbits"] for s in stats.values()) == 171
    for h, s in sorted(stats.items()):
        print("h", h, "weighted orbits", s["weighted_orbits"],
              "(representative defects, labelled defects):",
              [(tag, s[tag+"_rep_defects"], s[tag+"_label_defects"])
               for tag in ("parallelogram", "linear_only", "survives")])
    print("Carrier-only survivors file:", survivor_file)
    for rec in examples:
        print("Carrier lift, not a length-68 counterexample:", rec)
```
