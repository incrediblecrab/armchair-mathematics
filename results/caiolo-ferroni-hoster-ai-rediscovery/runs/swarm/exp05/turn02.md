```python
from functools import cache
from math import comb, gcd, lcm
from time import monotonic

def direct_small():
    E = [(c << 2) | u for c in (1, 2, 4, 8, 15) for u in range(4)]
    level = {frozenset({0})}
    levels = []
    while level:
        levels.append([sum(1 << i for i, x in enumerate(E) if x in U)
                       for U in level])
        level = {U.union(x ^ y for y in U) for U in level for x in E if x not in U}
    r = len(levels) - 1
    chains = {0: {0: 1}}
    for j in range(1, r + 1):
        bit = 1 << (j - 1) if j < r else 0
        new = {}
        for F in levels[j]:
            a = {}
            for B, counts in chains.items():
                if B & ~F == 0:
                    for mask, n in counts.items():
                        key = mask | bit
                        a[key] = a.get(key, 0) + n
            new[F] = a
        chains.update(new)
    full = (1 << (r-1))-1
    f = chains[(1 << len(E))-1]
    beta = [f.get(s, 0) for s in range(full+1)]
    for j in range(r-1):
        bit = 1 << j
        for s in range(full+1):
            if s & bit:
                beta[s] -= beta[s ^ bit]
    g = [0]*((r-1)//2+1)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[full ^ s]
    return [len(a) for a in levels], tuple(g)

@cache
def gauss(n, k):
    return 1 if k in (0, n) else gauss(n-1, k-1) + (gauss(n-1, k) << k)

@cache
def q(d):
    return tuple((-1)**i * comb(d-i, i) for i in range(d//2+1))

@cache
def poly(p, j, circ, top=False):
    r = p+j
    groups = [[0]*((r-d)//2+1) for d in range(r+1)]
    groups[r][0] = 1
    for b in range(1, p+1):
        c = comb(p+int(circ and b < p), b)
        subcirc = circ and b == p
        for i in range(j+1-int(b == p)):
            d = r-b-i
            N = (c * gauss(j, i)) << (b*(j-i))
            row = groups[d]
            for t, x in enumerate(poly(b, i, subcirc)):
                row[t] += N*x
    v = [0]*((r-int(top))//2+1)
    for d in range(1, r+1):
        for h, x in enumerate(q(d-int(top))):
            s = x if d % 2 else -x
            for t, y in enumerate(groups[d]):
                v[h+t] += s*y
    return tuple(v)

def isolate(g):
    # Bernstein coefficients of (1-t)^n G(-t/(1-t)), up to positive scale.
    n = len(g)-1
    c = [comb(n, i) for i in range(n+1)]
    L, D = lcm(*c), gcd(*g)
    initial = [(-1)**i*(x//D)*(L//c[i]) for i, x in enumerate(g)]
    boxes = []
    def visit(a, h, k):
        signs = [v > 0 for v in a if v]
        changes = sum(s != t for s, t in zip(signs, signs[1:]))
        if changes == 0:
            return
        if changes == 1:
            boxes.append((k, k+1, h))
            return
        if h >= 200:
            raise ArithmeticError("unresolved dyadic interval", h, k)
        left, right = [], []
        for j in range(n, -1, -1):
            left.append(a[0] << j)
            right.append(a[-1] << j)
            a = [u+v for u, v in zip(a, a[1:])]
        visit(left, h+1, 2*k)
        if left[-1] == 0:
            boxes.append((2*k+1, 2*k+1, h+1))
        visit(right[::-1], h+1, 2*k+1)
    visit(initial, 0, 0)
    return boxes

t0 = monotonic()
sizes, small = direct_small()
assert small == poly(4, 2, True, True) == (1860, 25073, 27519)
print("independent flat enumeration (5,2): rank sizes", sizes, "flag-h gamma", small, flush=True)

for m in range(5, 53):
    for k in (m-3, m-2):
        r = m-1+k
        g = poly(m-1, k, True, True)
        boxes = isolate(g)
        n = len(g)-1
        if not (all(x > 0 for x in g) and len(boxes) == n):
            print("INSPECT", (m,k), "gamma", g, "isolated distinct roots", boxes, flush=True)
            raise SystemExit
        if (m,k) in ((22,20),(23,20)) or m % 5 == 0 or r >= 96:
            # Counts on either side of z=-1; dyadic t=1/2 corresponds to z=-1.
            near = sum(a != b and 2*b <= (1 << h) or
                       a == b and 2*a < (1 << h) for a,b,h in boxes)
            at = sum(a == b and 2*a == (1 << h) for a,b,h in boxes)
            print((m,k), "rank", r, "degree", n,
                  "roots in (-inf,-1),{-1},(-1,0):", (n-near-at, at, near),
                  "max dyadic depth", max(h for a,b,h in boxes),
                  "seconds", round(monotonic()-t0, 1), flush=True)
    if monotonic()-t0 > 225:
        break
print("both diagonals complete for 5 <= m <=", m, flush=True)
```
