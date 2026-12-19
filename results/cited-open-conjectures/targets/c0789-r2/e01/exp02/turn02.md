```python
from itertools import combinations

n = 154
seed = frozenset((0, 1, 4, 13, 28, 33, 47, 54, 64, 70, 72))

def dist(i, j):
    d = (i - j) % n
    return min(d, n - d)

def distances(C):
    return {dist(i, j) for i, j in combinations(C, 2)}

allowed = set(range(1, 77))
cores = [seed]
for old in sorted(seed):
    for new in sorted(set(range(n)) - seed):
        C = (seed - {old}) | {new}
        ds = distances(C)
        if len(ds) == 55 and ds <= allowed:
            print("valid replacement:", old, "->", new)
            cores.append(C)

for C in cores:
    # (a^i b)(a^j b)^-1 = a^(i-j), independently of r.
    # The seven outside marks must realize all 21 missing distances.
    missing = allowed - distances(C)
    assert len(missing) == 21
    print("core:", sorted(C), "missing distances:", sorted(missing))

    # For any required distance d, translate the outside exponents alone
    # to anchor its endpoints at 0,d. This preserves their internal differences.
    def third_marks(d):
        return [x for x in range(n) if
                {d, dist(0, x), dist(d, x)} <= missing and
                len({d, dist(0, x), dist(d, x)}) == 3]

    d, candidates = min(((d, third_marks(d)) for d in missing),
                        key=lambda item: (len(item[1]), item[0]))
    counts = [0] * 8
    for k in range(6):
        for extra in combinations(candidates, k):
            marks = (0, d, *extra)
            ds = distances(marks)
            if ds <= missing and len(ds) == len(marks) * (len(marks)-1) // 2:
                counts[len(marks)] += 1
    print("required anchor:", (0, d), "eligible third marks:", candidates)
    print("anchored sets passing internal differences, sizes 2..7:", counts[2:])
```
