```python
from collections import Counter
from functools import cache
from itertools import product
from math import isqrt
import sympy as sp

S = 10**24

@cache
def unit_bounds(t):
    # Integer endpoints for S/sqrt(t), with exact endpoints for rational ties.
    a = isqrt(S*S // t)
    return a, a + int(a*a*t != S*S)

def bounds(terms):
    lo = hi = 0
    for t, m in terms.items():
        a, b = unit_bounds(t)
        if m < 0:
            a, b = b, a
        lo += m*a
        hi += m*b
    return lo, hi

def margins(h, b, ell, clique):
    dx = ell + 1 + b[0]
    p = [v + 1 + int(i < h-1) for i, v in enumerate(b)]
    q = [1 + (b[i-1] if i else 1)
         + (b[i+1] if i < h-1 else clique*(b[i]-1)) for i in range(h)]

    # Key t represents a signed multiplicity of 1/sqrt(t).
    cap = Counter()
    cap[dx] += ell
    cap[dx*p[0]] += 1
    cap[dx*q[0]] += b[0]
    for i in range(h):
        cap[p[i]*q[i]] += b[i]
        if i:
            cap[p[i-1]*p[i]] += 1
            cap[q[i-1]*q[i]] += b[i-1]*b[i]
    cap[q[-1]**2] += clique*b[-1]*(b[-1]-1)//2

    delta = cap.copy()
    delta[ell+1] -= ell
    delta[2*(ell+1)] -= 1
    delta[4] -= h-2
    delta[2] -= 1

    handled = cap.copy()
    handled[dx] -= 1
    handled[2*dx] += 1
    handled[4] += h-1
    handled[2] += 1
    handled[1] -= h+1

    terminal_strict = max(p[-1], q[-1]) > max(dx, *p[:-1], *q[:-1])
    return delta, handled, terminal_strict

rows = []
for h in range(2, 7):
    for b in product((1, 4, 16, 64), repeat=h):
        for ell, clique in product((2, 8, 32, 128, 512), (0, 1)):
            key = h, b, ell, clique
            a, z, strict = margins(*key)
            rows.append((key, strict, bounds(a), bounds(z)))

def exact(key, j):
    return sum((sp.Integer(m)/sp.sqrt(t) for t, m in margins(*key)[j].items()),
               sp.Integer(0)).expand()

def summarize(label, group, details):
    print(label, "parameter tuples:", len(group))
    for j, name in enumerate(("cap minus path", "handled minus radius")):
        i = j+2
        upper = min(r[i][1] for r in group)
        contenders = [r for r in group if r[i][0] <= upper]
        val = exact(contenders[0][0], j)
        assert all(sp.simplify(exact(r[0], j)-val) == 0 for r in contenders)
        pos = sum(r[i][0] > 0 for r in group)
        neg = sum(r[i][1] < 0 for r in group)
        print(" ", name, "certified (+,-,unresolved):", (pos, neg, len(group)-pos-neg),
              "min:", val.evalf(12), "attainers:", len(contenders))
        if details:
            print("   exact:", val, "tuples (h,b,ell,clique):", [r[0] for r in contenders])

assert len(rows) == 54560
summarize("Full grid", rows, True)
for h in range(2, 7):
    summarize(f"h={h}", [r for r in rows if r[0][0] == h], False)
summarize("Strict terminal-layer maximum, including decorated root in comparison",
          [r for r in rows if r[1]], True)
```
