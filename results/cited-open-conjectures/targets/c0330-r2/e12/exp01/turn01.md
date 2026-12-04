```python
from functools import cache
from itertools import combinations, permutations
from math import comb

R, Y = range(7), range(9)  # Separate local labels; Y centers are 0..3.
def edge(u, v):
    return (min(u, v), max(u, v))

missing = {edge(i, (i + 1) % 7) for i in R} | {(1, 4), (2, 5), (3, 6)}
ER = set(combinations(R, 2)) - missing
HY = {(u, v) for u, v in combinations(Y, 2) if u < 4 or v == u + 1}
assert (len(missing), len(ER), len(HY)) == (10, 11, 30)

def r_patterns(b, e):
    """Project witnesses using e onto R. A pattern records the roles left for Y."""
    cap = [4 if r in (0, b) else 3 for r in R]
    adj = ER | {e}
    eligible = [r for r in R if cap[r] + sum(r in a for a in adj) >= 8]
    patterns = set()
    for nc in range(min(4, len(eligible)) + 1):
        for centers in combinations(eligible, nc):
            if not set(combinations(centers, 2)) <= adj:
                continue
            cy = 4 - nc
            pool = [r for r in R if r not in centers and cap[r] >= cy
                    and all(edge(r, c) in adj for c in centers)]
            needed = set(e) - set(centers)
            if not needed <= set(pool):
                continue
            for t in range(len(needed), min(5, len(pool)) + 1):
                if any(cap[c] < cy + 5 - t for c in centers):
                    continue
                for rp in permutations(pool, t):
                    if not needed <= set(rp):
                        continue
                    for slots in combinations(range(5), t):
                        path = [-1] * 5
                        for i, r in zip(slots, rp):
                            path[i] = r
                        rr = {edge(u, v) for u, v in zip(path, path[1:])
                              if u >= 0 and v >= 0}
                        if not rr <= adj or (len(needed) == 2 and e not in rr):
                            continue
                        if any(cy + (i > 0 and path[i-1] < 0)
                               + (i < 4 and path[i+1] < 0) > cap[path[i]]
                               for i in slots):
                            continue
                        patterns.add((cy, tuple(i for i in range(5) if path[i] < 0)))
    return patterns

@cache
def y_fits(f, cy, slots):
    adj = HY - {f}
    for centers in combinations(Y, cy):
        if not set(combinations(centers, 2)) <= adj:
            continue
        pool = [v for v in Y if v not in centers
                and all(edge(v, c) in adj for c in centers)]
        for p in permutations(pool, len(slots)):
            if all(edge(p[i], p[i+1]) in adj for i in range(len(p)-1)
                   if slots[i+1] == slots[i] + 1):
                return True
    return False

# For a single pair this is exact: every required cross edge is counted in
# its R row, and unused entries can fill each row independently to its quota.
# Different pairs are even allowed different matrices. Failure in this
# relaxation excludes simultaneous repair without any target-free assumption.
fs = [(0, 4)] + sorted(HY - {(0, 4)})
survivors = 0
for b in range(1, 7):
    patterns = {e: r_patterns(b, e) for e in sorted(missing)}
    groups = {}
    for f in fs:
        impossible = tuple(e for e, ps in patterns.items()
                           if not any(y_fits(f, *p) for p in ps))
        groups.setdefault(impossible, []).append(f)
        survivors += not impossible
    for impossible, deletions in groups.items():
        print(f"b={b}, f={'all 30' if len(deletions) == 30 else deletions}, "
              f"pairs that cannot create a new copy={impossible}")

print("Profiles surviving all ten individual tests:", survivors, "of", 6 * len(fs))
print("Labeled hosts covered:", 6 * len(fs) * comb(9, 4)**2 * comb(9, 3)**5)
print("Host edges:", len(HY)-1 + len(ER) + 2*4 + 5*3,
      "benchmark:", comb(4, 2) + 4*12 + (5*12-4+5)//6)
```
