```python
from fractions import Fraction

Q = 1 << 92
n, k, m, L = 35, 7, 8, 19
assert n == k + m + L + 1

def above(a, p):
    # At x=p/Q>0 the leaf block of xI-A is positive. Eliminate it
    # and scale the remaining path matrix by a positive integer.
    h = min(p & -p, Q)
    t, d = p // h, Q // h
    tt, dd = t*t, d*d
    off_sq = tt*dd
    prev, cur, last, changes = 0, 1, 1, 0
    for ai in a:
        prev, cur = cur, (tt - ai*dd)*cur - off_sq*prev
        if cur:
            sign = 1 if cur > 0 else -1
            changes += sign != last
            last = sign
    # Sturm variations of the leading minors, omitting zeros.
    return changes

def roots_and_gap(a):
    ceiling = (max(ai + (i > 0) + (i+1 < len(a))
                   for i, ai in enumerate(a)) + 1)*Q
    roots = []
    for rank in (1, 2):
        lo, hi = 0, ceiling
        while hi - lo > 1:
            mid = (lo + hi)//2
            if above(a, mid) >= rank:
                lo = mid
            else:
                hi = mid
        assert lo > 0 and above(a, lo) >= rank > above(a, hi)
        roots.append((lo, hi))
    (l1, u1), (l2, u2) = roots
    return (l1-u2, u1-l2), roots

def best(rows):
    upper = min(g[1] for _, g, _ in rows)
    return [r for r in rows if r[1][0] <= upper]

def scaled72(interval):
    step = Q >> 72
    return interval[0]//step, -(-interval[1]//step)

def ratio6(g, c):
    low = Fraction(g[0], c[1])*10**6
    high = Fraction(g[1], c[0])*10**6
    return low.__floor__(), high.__ceil__()

comets = []
for j in range((n-2)//2 + 1):
    a = [0]*(n-2*j)
    a[0] = a[-1] = j
    comets.append((j, *roots_and_gap(a)))
cw = best(comets)
G = min(r[1][0] for r in comets), min(r[1][1] for r in comets)
print("comets tested:", len(comets), "winning k:", [r[0] for r in cw])
print("2^72 G enclosure:", scaled72(G))

trees = []
for b in range(1, m):
    for s in range(1, L):
        a = [0]*(L+1)
        a[0], a[L-s], a[L] = k, b, m-b
        assert len(a) + sum(a) == n
        trees.append(((b, s), *roots_and_gap(a)))

print("tested, strict losses, strict wins:",
      len(trees), sum(g[0] > G[1] for _, g, _ in trees),
      sum(g[1] < G[0] for _, g, _ in trees))
for b in range(1, m):
    winners = best([r for r in trees if r[0][0] == b])
    print("b:", b, "best s:", [r[0][1] for r in winners],
          "10^6 * gap/G enclosures:", [ratio6(r[1], G) for r in winners])

winners = best(trees)
for key, gap, roots in winners:
    print("overall best (b,s):", key, "2^72 enclosures for lambda1, lambda2, gap:",
          *(scaled72(i) for i in [*roots, gap]))
for j, gap, roots in cw:
    print("winning comet k:", j, "2^72 enclosures for lambda1, lambda2, gap:",
          *(scaled72(i) for i in [*roots, gap]))
rest = [r for r in trees if r not in winners]
if rest:
    print("next (b,s) and 10^6 * gap/G:",
          [(r[0], ratio6(r[1], G)) for r in best(rest)])
```
