```python
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement

def parents(h, triple):
    p = [-1, 0, 0, 0]
    level = [1, 2, 3]
    for _ in range(1, h):
        start = len(p)
        p.extend(u for u in level for _ in range(2))
        level = list(range(start, len(p)))
    A = 2 ** (h - 1)
    for i, a in enumerate(triple):
        p.extend(u for u in level[i*A:i*A+a] for _ in range(2))
    assert len(p) == 1 + 3*(2**h - 1) + 2*sum(triple)
    return p

def distance_product(p, x):
    s = x.copy()
    for u in range(len(p)-1, 0, -1):
        s[p[u]] += s[u]
    # Each edge contributes its descendant weight to the root distance sum.
    y = [sum(s[1:])]
    for u in range(1, len(p)):
        y.append(y[p[u]] + s[0] - 2*s[u])
    return y

@cache
def bounds(h, t, j):
    p = parents(h, t)
    x = [1] * len(p)
    for _ in range(j):
        x = distance_product(p, x)
    y = distance_product(p, x)
    lo = hi = 0
    for i in range(1, len(p)):
        if y[i]*x[lo] < y[lo]*x[i]:
            lo = i
        if y[i]*x[hi] > y[hi]*x[i]:
            hi = i
    return Fraction(y[lo], x[lo]), Fraction(y[hi], x[hi])

def enclosure(lo, hi, scale=10**6):
    return f"[{(lo*scale)//1}, {-((-hi*scale)//1)}]/{scale}"

C, R = (8, 4, 0), (4, 4, 4)
for j in range(33):
    lc, uc = bounds(4, C, j)
    lr, ur = bounds(4, R, j)
    if uc < lr or ur < lc:
        print("n=70 first separating j:", j)
        print("complete exact interval:", lc, uc)
        print("balanced exact interval:", lr, ur)
        break
lc, uc = bounds(4, C, 20)
lr, ur = bounds(4, R, 20)
print("n=70 j=20 radii, complete and balanced:", enclosure(lc, uc), enclosure(lr, ur))
print("n=70 balanced minus complete:", enclosure(lr-uc, ur-lc))

for h in (3, 4, 5):
    A = 2**(h-1)
    rows = []
    ks = set()
    for ascending in combinations_with_replacement(range(A+1), 3):
        t = ascending[::-1]
        k = sum(t)
        if not A < k < 3*A:
            continue
        ks.add(k)
        c = (A, min(A, k-A), max(0, k-2*A))
        if t == c:
            continue
        for j in (20, 40, 80):
            lc, uc = bounds(h, c, j)
            lt, ut = bounds(h, t, j)
            low, high = lt-uc, ut-lc
            if low > 0 or high < 0:
                break
        rows.append((low, high, k, t, c, j))
    larger = sum(r[0] > 0 for r in rows)
    smaller = sum(r[1] < 0 for r in rows)
    print("h, orders, rivals, larger, smaller, unresolved, max j:",
          h, len(ks), len(rows), larger, smaller, len(rows)-larger-smaller, max(r[5] for r in rows))
    best = min(rows, key=lambda r: r[1])
    low, high, k, t, c, j = best
    print("minimum rival-minus-complete gap:", enclosure(min(r[0] for r in rows), high),
          "attainer certified:", all(high < r[0] for r in rows if r is not best),
          "n, rival, complete, j:", 1+3*(2**h-1)+2*k, t, c, j)
    if smaller:
        print("counterexample exact bounds (rival, complete):", bounds(h, t, j), bounds(h, c, j))
```
