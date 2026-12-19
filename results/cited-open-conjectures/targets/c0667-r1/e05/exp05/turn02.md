```python
from fractions import Fraction
from math import comb
from time import monotonic

# Vary the starting allocation as well as (b,s), but keep the same
# one-sided split. Keys are (k,b,c,d,s), with m=b+c and L=d+s.
Q = 1 << 92

def inertia(a, p):
    h = min(p & -p, Q)
    t2, q2 = (p // h)**2, (Q // h)**2
    off2 = t2 * q2
    prev, cur, last, changes = 0, 1, 1, 0
    for ai in a:
        prev, cur = cur, (t2 - ai*q2)*cur - off2*prev
        if cur:
            sign = 1 if cur > 0 else -1
            changes += sign != last
            last = sign
    return changes

def gap(a, cutoff=None):
    # Simultaneously bracket both ranked roots. A tree is discarded only
    # when lambda1's lower endpoint minus lambda2's upper exceeds cutoff.
    l1 = l2 = 0
    h1 = h2 = Q << (max(a) + 2).bit_length()
    while h1-l1 > 1:
        p, q = (l1+h1)//2, (l2+h2)//2
        cp = inertia(a, p)
        cq = cp if p == q else inertia(a, q)
        if cp >= 1: l1 = p
        else: h1 = p
        if cq >= 2: l2 = q
        else: h2 = q
        if cutoff is not None and l1-h2 > cutoff:
            return None
    return l1-h2, h1-l2

def sites(k, b, c, d, s):
    a = [0]*(d+s+1)
    a[0], a[d], a[-1] = k, b, c
    return a

def reduced(rows):
    upper = min(g[1] for g in rows.values())
    return {key:g for key,g in rows.items() if g[0] <= upper}

def scaled(g, scale):
    return g[0]*scale//Q, -(-g[1]*scale//Q)

def ratio6(g, G):
    return (10**6*g[0]//G[1], -(-10**6*g[1]//G[0]))

start = monotonic()
for n in range(21, 46):
    comets = {}
    for j in range((n-2)//2 + 1):
        a = [0]*(n-2*j)
        a[0] = a[-1] = j
        comets[j] = gap(a)
    cw = reduced(comets)
    G = min(g[0] for g in cw.values()), min(g[1] for g in cw.values())

    # Seed with a known feasible split, not an assumed winner.
    j = next(iter(cw))
    L = n-2*j-2
    seed = (j, 1, j, L//2, L-L//2)
    assert min(seed) >= 1
    best = {seed:gap(sites(*seed))}
    upper = best[seed][1]
    tested = labeled = 0
    for k in range(1, n):
        for c in range(k, n-k-3+1):
            for b in range(1, n-k-c-2):
                L = n-1-k-b-c
                for d in range(1, (L//2 if k == c else L-1)+1):
                    s = L-d
                    key = (k,b,c,d,s)
                    tested += 1
                    labeled += 1 if k == c and d == s else 2
                    g = gap(sites(*key), upper)
                    if g is not None:
                        best[key] = g
                        upper = min(upper, g[1])
    assert labeled == comb(n-2, 4)
    best = reduced(best)
    B = min(g[0] for g in best.values()), min(g[1] for g in best.values())
    print(n, "tested up to reflection:", tested, "comet k:", list(cw),
          "best (k,b,c,d,s):", list(best), "2^72 gap:", scaled(B, 1<<72),
          "10^6 ratio:", ratio6(B, G), "all strictly lose:", B[0] > G[1],
          "elapsed sec:", round(monotonic()-start,1), flush=True)
```
