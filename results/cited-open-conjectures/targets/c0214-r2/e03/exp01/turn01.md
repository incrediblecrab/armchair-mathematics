```python
from math import comb, lcm
from fractions import Fraction
from functools import cache
from time import monotonic

def ideals(lam, prefix=()):
    i = len(prefix)
    if i == len(lam):
        yield prefix
        return
    hi = min(lam[i], max(0, prefix[-1] - 1)) if i else lam[0]
    for x in range(hi + 1):
        yield from ideals(lam, prefix + (x,))

def connected(lam, mu):
    rows = [(i, i + a + 1, i + b) for i, (a, b) in enumerate(zip(mu, lam)) if a < b]
    return all(j == i + 1 and max(a, c) <= min(b, d)
               for (i, a, b), (j, c, d) in zip(rows, rows[1:]))

@cache
def derivative_weights(d):
    # Collect F(n) in sum_k (-1)^(k-1) Delta^k F(0)/k, using F(0)=0.
    D = lcm(*range(1, d + 1))
    w = tuple((-1)**(n-1) * comb(d, n) * (D // n) for n in range(1, d + 1))
    return D, w

def search():
    seen = set()
    started = monotonic()
    for r in range(3, 7):
        total = cores = zero = straight = down = flat = up = 0
        least = None
        for mask in range(1 << (r-1)):
            nu = tuple(x for x in reversed(range(1, r)) if mask & (1 << (x-1)))
            lam = (r+1, r) + nu
            states = list(ideals(lam))
            ix = {a: i for i, a in enumerate(states)}
            targets = [(i, a, sum(lam)-sum(a)) for i, a in enumerate(states)
                       if a[0] < lam[0] and a[1] < lam[1] and connected(lam, a)]
            cores += len(targets)

            # At one descending label, any filter may be removed. Its cells
            # have exactly one removal order in reverse row-major order.
            groups = []
            for row in reversed(range(len(lam))):
                for x in reversed(range(1, lam[row]+1)):
                    flag = 1 if (row, x) == (1, r) else 2 if (row, x) == (0, r+1) else 0
                    if not groups or groups[-1][0] != flag:
                        groups.append((flag, []))
                    edges = groups[-1][1]
                    for i, a in enumerate(states):
                        if a[row] == x:
                            b = a[:row] + (x-1,) + a[row+1:]
                            if b in ix:
                                edges.append((i, ix[b]))

            previous = {}
            for L in range(9-r, 33-r):
                outer = (r+1+L, r+L) + nu
                p = [0]*len(states)
                q = p.copy()
                p[ix[lam]] = q[ix[lam]] = 1
                values = [[] for _ in targets]
                for n in range(1, max(m for _, _, m in targets) + 2*L + 1):
                    # n=t-label. Weight each branch precisely when the
                    # corresponding attachment disappears, including ties.
                    for flag, edges in groups:
                        if flag:
                            if flag == 1:
                                a, b = comb(n+L-1, L), comb(n+L, L+1)
                            else:
                                a, b = comb(n+L, L), comb(n+L-1, L-1)
                            for i, j in edges:
                                p[j] += a*p[i]
                                q[j] += b*q[i]
                        else:
                            for i, j in edges:
                                p[j] += p[i]
                                q[j] += q[i]
                    for v, (i, _, _) in zip(values, targets):
                        v.append(p[i]-q[i])

                for v, (i, mu, m) in zip(values, targets):
                    d = m + 2*L
                    D, w = derivative_weights(d)
                    assert v[0] == 1
                    N = sum(a*b for a, b in zip(w, v))
                    H = Fraction(N, D)
                    inner = tuple(x for x in mu if x)
                    if H < 0:
                        print("NEGATIVE: r,L,outer,inner,d,H =", r,L,outer,inner,d,H)
                        print("F(0)..F(d) =", [0]+v[:d], flush=True)
                        return
                    if least is None or H < least[0]:
                        least = (H, outer, inner, L, d)
                    if i in previous:
                        down += H < previous[i]
                        flat += H == previous[i]
                        up += H > previous[i]
                    previous[i] = H
                    zero += H == 0
                    straight += not inner
                    seen.add((outer, inner))
                    total += 1
        print("r,cores,tests,straight,zeros,decreases,ties,increases =", 
              r,cores,total,straight,zero,down,flat,up)
        print("min H,outer,inner,L,d =", *least, "elapsed seconds =", round(monotonic()-started, 2),
              flush=True)
    print("Distinct extended (outer,inner) pairs:", len(seen))

search()
```
