```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod

def verify(m):
    n = 3*m
    D = list(combinations_with_replacement(range(m+1), 3))
    orbits = [set(permutations(a)) for a in D]
    weights = [len(o)*prod(comb(m, x) for x in a) for a, o in zip(D, orbits)]
    below = [sum(1 << j for j, b in enumerate(D)
                 if all(x <= y for x, y in zip(b, a))) for a in D]
    ds = range(m, (n-2)//2+1)
    bounds = {d: comb(n, d) for d in ds}
    middle = {d: sum(1 << k for k in range(d+1, n-d)) for d in ds}
    shapes = {d: [s for s in D if sum(s) == d+1] for d in ds}
    cols = {}
    for ss in shapes.values():
        for s in ss:
            cols[s] = []
            for t in product(*(range(k+1) for k in s)):
                upper = tuple(x+m-y for x, y in zip(t, s))
                col = sum(1 << i for i, o in enumerate(orbits)
                          if any(all(lo <= x <= hi for lo, x, hi in zip(t, v, upper))
                                 for v in o))
                cols[s].append(col)
            cols[s].sort(key=int.bit_count)

    signatures = {d: Counter() for d in ds}
    best_central = {d: (-1, 0) for d in ds}
    count = 0

    def branch(left, selected, size, ranks):
        nonlocal count
        if left:
            i = left.bit_length()-1
            branch(left ^ (1 << i), selected, size, ranks)
            branch(left & ~below[i], selected | (1 << i), size + weights[i],
                   ranks | (1 << sum(D[i])))
            return
        count += 1
        for d in ds:
            central = bool(ranks & middle[d])
            if size <= bounds[d] and (not central or size <= best_central[d][0]):
                continue
            sig = sum(1 << j for j, s in enumerate(shapes[d])
                      if all(selected & col for col in cols[s]))
            if size > bounds[d]:
                signatures[d][sig] += 1
            if central and not sig and size > best_central[d][0]:
                best_central[d] = size, selected

    branch((1 << len(D))-1, 0, 0, 0)
    print("m", m, "profiles", count)
    for d in ds:
        hist = signatures[d]
        assert hist[0] == 0
        hits = [sum(v for sig, v in hist.items() if sig & (1 << j))
                for j in range(len(shapes[d]))]
        order = sorted(range(len(hits)), key=lambda j: -hits[j])
        for k in range(1, len(order)+1):
            cover = next((js for js in combinations(order, k)
                          if all(sig & sum(1 << j for j in js) for sig in hist)), None)
            if cover is not None:
                break
        size, selected = best_central[d]
        print(" d", d, "overweight", sum(hist.values()),
              "minimum cover (shape, overweight profiles it shatters on):",
              [(shapes[d][j], hits[j]) for j in cover],
              "max admissible with a rank strictly between d and n-d:", size,
              "profile:", [a for i, a in enumerate(D) if selected & (1 << i)])

for m in (4, 5, 6):
    verify(m)
```
