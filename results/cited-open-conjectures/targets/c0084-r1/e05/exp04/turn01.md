```python
from collections import Counter
from itertools import combinations, groupby

# (a,b) denotes a*N+b. For a finite parameter all slopes are zero.
Z = (0, 0)
pairs = list(combinations(range(3), 2))

def add(x, y):
    return (x[0] + y[0], x[1] + y[1])

def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])

def length(v):
    total = Z
    for i, j in pairs:
        a, b = sub(v[j], v[i])
        assert a % 3 == 0
        f = (a // 3, b // 3)
        total = add(total, f if f >= Z else (-f[0], -f[1]))
    return total

def coatoms(v):
    target = sub(length(v), (0, 1))
    out = set()
    for i, j in pairs:
        a, b = sub(v[i], v[j])
        # Each base is 3 times either 0 or floor((v[i]-v[j])/3).
        for base in {Z, (a, 3 * (b // 3))}:
            for k in range(-3, 4):
                shift = add(base, (0, 3*k))
                u = list(v)
                u[i], u[j] = add(v[j], shift), sub(v[i], shift)
                u = tuple(u)
                if length(u) == target:
                    out.add(u)
    return out

# Exhaustiveness of the two bases above:
# L(v)=sum_{i<j}|v[j]-v[i]|/3 differs from length(v) by at most 2.
# For D=(v[i]-v[j])/3, the swapped pair's absolute difference, in
# units of 3, changes in magnitude by 2*dist(t,{0,D}). The other two
# terms combined change in the same direction: for fixed c their sum
# is max(|a-b|, |a+b-2c|), and the sum of the swapped entries is fixed.
# A cover thus has 2*dist(t,{0,D}) <= 2+1+2 = 5.

def adjacent(v, u):
    for i, j in pairs:
        k = 3-i-j
        if (v[k] == u[k] and
            (u[i][1]-v[j][1]) % 3 == 0 and
            (u[j][1]-v[i][1]) % 3 == 0):
            return True  # equality of window sums forces opposite shifts
    return False

def maximal(v):
    return v[0] > v[1]

def compute(n):
    w = ((3, 1), (-3, 2), (0, 3)) if n is None else (
        (0, 1+3*n), (0, 2-3*n), (0, 3))
    assert length(w) == ((4, 0) if n is None else (0, 4*n))
    lev = [{w}]
    for _ in range(5):
        lev.append(set().union(*(coatoms(v) for v in lev[-1])))

    up, q, witness = {}, {}, {}
    for r, layer in enumerate(lev):
        for v in layer:
            up[v] = [(d, u) for d in range(1, r+1, 2)
                     for u in lev[r-d] if adjacent(v, u)]
            q[v] = len(up[v])-r  # all length(v) downward reflections count
            assert q[v] >= 0 and (r > 2 or q[v] == 0)
            witness[v] = v if q[v] else next(
                (witness[u] for d, u in up[v] if d == 1 and witness[u] is not None),
                None)

    starts = sorted(v for v in lev[5] if maximal(v))
    zero = [x for x in starts if q[x] == 0]
    eligible = [x for x in zero if witness[x] is not None]
    profiles = Counter(tuple(sum(d == h for d, u in up[x]) for h in (1, 3, 5))
                       for x in starts)
    detectors, failures, example = Counter(), [], None
    for x in eligible:
        pos = [(d, y) for d, y in up[x] if q[y] > 0]
        kept = [(d, y) for d, y in pos if maximal(y)]
        detectors[len(pos), len(kept)] += 1
        if example is None or not kept:
            example = (x, witness[x], q[witness[x]],
                       [(d, y, q[y]) for d, y in up[x] if maximal(y)])
        if not kept:
            failures.append(example)
    summary = (tuple(map(len, lev)), len(starts), len(zero), len(eligible),
               len(failures), tuple(sorted(profiles.items())),
               tuple(sorted(detectors.items())))
    return summary, example, failures

# Symbolic tail certificate: the trial windows at depth d have slopes
# permuting {3,-3,0} and intercepts of absolute value <= 3+11*d.
# Indeed the second base keeps the slopes and shifts each old entry by
# at most 2+3*3; the first base swaps slopes and shifts by at most 9.
# At d<=5 the bound is 58. For N>=40, 3*N>116, so coordinate order
# and equality, even between different windows, agree with lexicographic
# coefficient comparison. Every trial length has slope 4; hence length
# equality cannot introduce additional exceptional parameters.
params = list(range(2, 40)) + [None]
results = [(n, *compute(n)) for n in params]
print("Fields: layer sizes (gaps 0..5), maximal starts, zero starts,",
      "zero with positivity above, failures, (A,B,E) histogram,",
      "(positive neighbors, maximal positive neighbors) histogram")
for summary, rows in groupby(results, key=lambda row: row[1]):
    rows = list(rows)
    lo, hi = rows[0][0], rows[-1][0]
    print("N =", (lo if lo is not None else 40), "..",
          (hi if hi is not None else "infinity"), ":", summary)
    if rows[0][2] is not None:
        print("Example at first parameter (slope,intercept entries):", rows[0][2])
for n, _, _, failures in results:
    if failures:
        print("FAILURE certificates at", n if n is not None else "all N>=40",
              failures)
```
