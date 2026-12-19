```python
import itertools as it
import json
import tempfile
from collections import Counter
from pathlib import Path
import numpy as np

# An affine basis of a d-flat has r=d+1 points. Use barycentric
# coordinates with the last trit implicit; labels encode the first d trits.
occ = np.array(list(it.product(range(3), repeat=8)), dtype=np.int16)
sizes = occ.sum(axis=1)
catalog = []
for r in range(1, 9):
    d, m, q = r - 1, 8 - r, 3**(r - 1)
    pow3 = 3**np.arange(d, dtype=np.int32)
    raw = (np.arange(q)[:, None] // pow3 % 3).astype(np.int16)
    bary = np.column_stack((raw, (1 - raw.sum(axis=1)) % 3)).astype(np.int16)
    basis = tuple(map(int, pow3)) + (0,)
    weights = np.append(pow3, 0)
    swaps = [(bary[:, np.r_[0:i, i+1, i, i+2:r]] @ weights).tolist()
             for i in range(r-1)]
    third = None
    if m:
        third = np.zeros((q, q), dtype=np.int16)
        for i, p in enumerate(pow3):
            third += ((-raw[:, i, None] - raw[None, :, i]) % 3) * int(p)
    pivots = {}
    seen = set()
    raw_orbits, kept = Counter(), Counter()
    for extra in it.combinations_with_replacement(range(q), m):
        if extra in seen:
            continue
        U = basis + extra
        mult = Counter(U)
        # Two disjoint constant triples force a 15-zero by the block
        # argument; in a cap all zero triples are constant.
        if sum((2*v)//3 for v in mult.values()) >= 2:
            continue
        if m and any(int(third[a, b]) in mult for a, b in it.combinations(mult, 2)):
            continue

        # Exact affine equivalence: permute the ordered basis, or exchange
        # one basis column with an extra column having nonzero pivot.
        stack = [extra]
        seen.add(extra)
        while stack:
            E = stack.pop()
            neighbors = [tuple(sorted(s[x] for x in E)) for s in swaps]
            for j, x in enumerate(E):
                for i in np.flatnonzero(bary[x]):
                    i = int(i)
                    key = (i, x)
                    if key not in pivots:
                        u = (bary[:, i] * bary[x, i]) % 3
                        new = (bary - u[:, None] * bary[x]) % 3
                        new[:, i] = u
                        pivots[key] = (new @ weights).tolist()
                    p = pivots[key]
                    neighbors.append(tuple(sorted(p[y] for y in
                                                  E[:j] + (basis[i],) + E[j+1:])))
            for F in neighbors:
                if F not in seen:
                    seen.add(F)
                    stack.append(F)

        h = len(mult)
        raw_orbits[h] += 1
        sums = ((occ @ raw[list(U)]) % 3) @ pow3
        layers = np.bincount(sizes*q + sums, minlength=17*q).reshape(17, q)
        if layers[15, 0]:
            continue
        if h == 7:
            g = next(x for x, v in mult.items() if v == 2)
            ij = [i for i, x in enumerate(U) if x == g]
            if np.any((sizes == 6) & (sums == 0) & (occ[:, ij].sum(axis=1) <= 1)):
                continue
        kept[h] += 1
        catalog.append(dict(d=d, U=list(U), support=h,
                            full=np.flatnonzero(np.all(layers > 0, axis=1)).tolist()))
    print("affine dimension", d, "cap orbits after two-triple filter", dict(raw_orbits),
          "after core-15 and disjoint (3,6) filters", dict(kept), flush=True)

out = Path(tempfile.mkdtemp(prefix="egz-eight-pair-")) / "cores.json"
out.write_text(json.dumps(catalog))
print("catalog", str(out), "size", len(catalog))
print("full-layer signatures (dimension, full layers):",
      sorted(Counter((a["d"], tuple(a["full"])) for a in catalog).items()))
```
