```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations

K = 48
SCALE = 10**8

def joined(h, s, t):
    base = 2**(h + 1) - 1
    a, b = base + 2*s, base + 2*t
    return ([-1] + [(i-1)//2 for i in range(1, a)] +
            [0] + [a + (i-1)//2 for i in range(1, b)])

def complete(n):
    p = [-1]
    for v in range(n):
        p.extend([v] * min(3 if v == 0 else 2, n-len(p)))
        if len(p) == n:
            break
    return p

def canonical(p):
    g = [[] for _ in p]
    for v in range(1, len(p)):
        u = p[v]
        assert 0 <= u < v
        g[u].append(v)
        g[v].append(u)
    deg = list(map(len, g))
    assert set(deg) == {1, 3}
    leaves = [v for v, d in enumerate(deg) if d == 1]
    remaining = len(p)
    while remaining > 2:
        remaining -= len(leaves)
        nxt = []
        for v in leaves:
            for u in g[v]:
                deg[u] -= 1
                if deg[u] == 1:
                    nxt.append(u)
        leaves = nxt
    assert len(leaves) == remaining
    def rooted(v, parent):
        return tuple(sorted(rooted(u, v) for u in g[v] if u != parent))
    if remaining == 1:
        return (1, rooted(leaves[0], -1))
    a, b = leaves
    return (2, tuple(sorted((rooted(a, b), rooted(b, a)))))

def dx(p, x):
    m = x.copy()
    for v in range(len(p)-1, 0, -1):
        m[p[v]] += m[v]
    y = [sum(m[1:])]
    for v in range(1, len(p)):
        y.append(y[p[v]] + m[0] - 2*m[v])
    return y

def bounds(p):
    x = [1]*len(p)
    for _ in range(K):
        x = dx(p, x)
    ratios = [Fraction(y, z) for y, z in zip(dx(p, x), x)]
    return min(ratios), max(ratios)

@cache
def reference(n):
    p = complete(n)
    return canonical(p), bounds(p)

def gap(x, y):
    return x[0]-y[1], x[1]-y[0]

def floor(q):
    return q.numerator // q.denominator

def enclosure(b):
    return (floor(SCALE*b[0]), -floor(-SCALE*b[1]))

def separator(smaller, larger):
    assert smaller[1] < larger[0]
    d = 1
    while True:
        q = Fraction(floor(smaller[1]*d)+1, d)
        if q < larger[0]:
            return str(q)
        d *= 10

print("Power k =", K, "; enclosure endpoints are integers in units of 1/", SCALE, sep="")
for h in (3, 4, 5):
    counts = Counter()
    groups = defaultdict(list)
    rows = []
    for s in range(1, 2**h):
        for t in range(s, 2**h):
            if not ((s | t) & 1):
                continue
            counts["eligible"] += 1
            p = joined(h, s, t)
            n = len(p)
            assert n == 2**(h+2)-2+2*(s+t)
            shape, c = reference(n)
            if canonical(p) == shape:
                counts["isomorphic"] += 1
                continue
            b = bounds(p)
            g = gap(b, c)
            if g[0] > 0:
                counts["C_smaller"] += 1
            elif g[1] < 0:
                counts["T_smaller"] += 1
                print("COUNTEREXAMPLE h,s,t,n =", (h,s,t,n),
                      "U(T) =", b[1], "L(C) =", c[0])
            else:
                counts["unresolved"] += 1
                print("OVERLAP h,s,t,n =", (h,s,t,n))
            rows.append((g, n, s, t, b, c))
            groups[n].append((s, t, b))

    print("h =", h, "comparison counts:", dict(counts))
    if not rows:
        continue
    g, n, s, t, b, c = min(rows, key=lambda row: row[0][1])
    other_lows = [r[0][0] for r in rows if (r[2],r[3]) != (s,t)]
    print("closest h,s,t,n =", (h,s,t,n),
          "certified unique closest =", all(g[1] < z for z in other_lows),
          "C, T, T-C enclosures =", enclosure(c), enclosure(b), enclosure(g),
          "separator =", separator(c,b) if g[0] > 0 else None)
    print("uniform lower bound on T-C (scaled) =",
          floor(SCALE*min(r[0][0] for r in rows)))

    progress = Counter()
    examples = []
    for n, splits in sorted(groups.items()):
        for (s1,t1,b1), (s2,t2,b2) in combinations(sorted(splits), 2):
            assert s1+t1 == s2+t2 and s1 < s2
            advantage = gap(b1, b2)  # less balanced minus more balanced
            if advantage[0] > 0:
                progress["balance_helps"] += 1
                examples.append((n,s1,t1,s2,t2,b1,b2,advantage))
            elif advantage[1] < 0:
                progress["balance_hurts"] += 1
            else:
                progress["unresolved"] += 1
    print("all fixed-order split-pair comparisons:", dict(progress))
    if examples:
        n,s1,t1,s2,t2,b1,b2,adv = examples[0]
        print("first balance improvement: n =", n, "less =", (s1,t1),
              "more =", (s2,t2), "less-minus-more =", enclosure(adv),
              "separator between more and less =", separator(b2,b1))
```
