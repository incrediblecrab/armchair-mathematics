```python
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb

S = 10**6

def enclosure(lo, hi):
    return (lo * S // 1, -((-hi * S) // 1))

def distance_product(parent, x):
    s = x.copy()
    for v in range(len(s) - 1, 0, -1):
        s[parent[v]] += s[v]
    total = s[0]
    s[0] = sum(s) - total  # Each edge contributes its subtree mass at the root.
    for v in range(1, len(s)):
        s[v] = s[parent[v]] + total - 2 * s[v]
    return s

def run(h):
    m = 2**(h - 1)
    base = [-1, 0, 0, 0]
    level = range(1, 4)
    for _ in range(1, h):
        first = len(base)
        base.extend(v for v in level for _ in range(2))
        level = range(first, len(base))
    assert len(base) == 6*m - 2 and len(level) == 3*m

    @lru_cache(None)
    def bounds(t, j):
        p = base + [level[b*m + i] for b, a in enumerate(t)
                    for i in range(a) for _ in range(2)]
        x = [1] * len(p)
        for _ in range(j):
            x = distance_product(p, x)
        y = distance_product(p, x)
        low = high = 0
        for i in range(1, len(x)):
            if y[i] * x[low] < y[low] * x[i]:
                low = i
            if y[i] * x[high] > y[high] * x[i]:
                high = i
        return Fraction(y[low], x[low]), Fraction(y[high], x[high])

    rows = []
    packed = 0
    for rev in combinations_with_replacement(range(m + 1), 3):
        t = rev[::-1]
        k = sum(t)
        c = tuple(min(m, max(0, k - b*m)) for b in range(3))
        if t == c:
            packed += 1
            continue
        for j in (12, 24, 48):
            lt, ut = bounds(t, j)
            lc, uc = bounds(c, j)
            if lt > uc or ut < lc:
                break
        rows.append((lt - uc, ut - lc, t, c, j, lt, ut, lc, uc))

    assert packed == 3*m + 1 and len(rows) + packed == comb(m + 3, 3)
    wins = [r for r in rows if r[1] < 0]
    losses = sum(r[0] > 0 for r in rows)
    print("h, packed, nonpacked, rho(T)>rho(C), rho(T)<rho(C), unresolved, max_j:",
          h, packed, len(rows), losses, len(wins), len(rows)-losses-len(wins),
          max(r[4] for r in rows))
    for _, _, t, c, j, lt, ut, lc, uc in wins[:3]:
        print("COUNTEREXAMPLE h,n,T,C,j,U(T),L(C):",
              h, len(base)+2*sum(t), t, c, j, ut, lc)

    def closest(label, group):
        r = min(group, key=lambda a: a[1])
        _, _, t, c, j, lt, ut, lc, uc = r
        isolated = all(r is a or r[1] < a[0] for a in group)
        print(label, "n,T,C,j:", len(base)+2*sum(t), t, c, j,
              "minimum gap enclosure:", enclosure(min(a[0] for a in group), r[1]),
              "unique closest certified:", isolated,
              "rho(C) enclosure:", enclosure(lc, uc),
              "rho(T) enclosure:", enclosure(lt, ut))

    closest("all k", rows)
    if h == 5:
        closest("k=17", [r for r in rows if sum(r[2]) == 17])

print("All printed enclosure endpoints are integers in units of 1/1000000.")
for height in (4, 5, 6):
    run(height)
```
