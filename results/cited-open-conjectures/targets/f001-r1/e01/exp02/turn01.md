```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import accumulate, combinations, product
from math import comb
import numpy as np

def parts(m, cap):
    if not m:
        yield ()
    for a in range(min(m, cap), 0, -1):
        for rest in parts(m-a, a):
            yield (a,) + rest

@cache
def predecessors(g, last):
    # Interlacing rows of size |g|-last, removing the last symbol.
    d = last - g[-1]
    if d < 0:
        return ()
    ranges = [range(min(d, a-b)+1) for a, b in zip(g, g[1:])]
    return tuple(tuple(a-i for a, i in zip(g, cut))
                 for cut in product(*ranges) if sum(cut) == d)

@cache
def kostka(g, a):
    if g == a:
        return 1
    if any(s < 0 for s in accumulate(x-y for x, y in zip(g, a))):
        return 0
    return sum(kostka(h, a[:-1]) for h in predecessors(g, a[-1]))

def buckets(n):
    rho = tuple(range(n-1, -1, -1))
    shifts = 5*np.arange(n, dtype=np.int64)
    place = np.int64(1) << shifts
    # Each field stores v_i+6 in [0,21], so ordinary integer addition
    # gives the exact packed vector after adding any <=6 distinct edges.
    base = sum((x+6)*w for x, w in zip(rho, place))
    edges = [place[i]-place[j] for i, j in combinations(range(n), 2)]
    # In colex order, the first C(h,j) sums use exactly the first h
    # edges as the available ground set (choosing j of them).
    pref = [np.zeros(1, dtype=np.int64)]
    for j in range(1, 6):
        pref.append(np.concatenate([w + pref[-1][:comb(h, j-1)]
                                    for h, w in enumerate(edges) if h >= j-1]))
    for r in (4, 5, 6):
        counts = Counter()
        seen = 0
        for h in range(r-1, len(edges)):
            lim = comb(h, r-1)
            for start in range(0, lim, 65536):
                z = base + edges[h] + pref[r-1][start:min(lim, start+65536)]
                seen += len(z)
                v = ((z[:, None] >> shifts) & 31).astype(np.int8)
                s = np.sort(v, axis=1)[:, ::-1]
                keep = np.all(s[:, :-1] != s[:, 1:], axis=1)
                v = v[keep]
                key = s[keep].astype(np.int64) @ place
                odd = np.zeros(len(v), dtype=bool)
                for i, j in combinations(range(n), 2):
                    odd ^= v[:, i] < v[:, j]
                counts.update(map(int, key[~odd]))
                counts.subtract(map(int, key[odd]))
        assert seen == comb(len(edges), r)
        B = {}
        for key, c in counts.items():
            if c:
                g = tuple(n-1 + ((key >> (5*i)) & 31)-6-rho[i] for i in range(n))
                assert sum(g) == n*(n-1) and min(g) >= 0
                assert sum(max(0, x-(n-1)) for x in g) <= r
                B[g] = c
        yield r, B

best = None
print("n r mass targets negative zero with_negative_summands min_net max_net", flush=True)
for n in range(7, 11):
    for r, B in buckets(n):
        k = comb(n, 2)-r
        for m in (r-2, r-1):
            rows = []
            shapes = list(parts(m, m))
            for u, w in product(shapes, repeat=2):
                if len(u)+len(w) > n:
                    continue
                delta = u + (0,)*(n-len(u)-len(w)) + tuple(-x for x in reversed(w))
                a = tuple(n-1+x for x in delta)
                terms = [(g, c, K) for g, c in B.items() if (K := kostka(g, a))]
                P = sum(c*K for g, c, K in terms if c > 0)
                Q = sum(-c*K for g, c, K in terms if c < 0)
                net = P-Q
                rows.append((net, Q))
                if net < 0:
                    print("COUNTEREXAMPLE n,k,alpha,P,Q,terms(g,bucket,K):",
                          n, k, a, P, Q, sorted(terms), flush=True)
                if P and (best is None or Fraction(Q, P) > best[0]):
                    best = (Fraction(Q, P), n, r, k, a, P, Q, net, sorted(terms))
            print(n, r, m, len(rows), sum(x<0 for x,q in rows),
                  sum(x==0 for x,q in rows), sum(q>0 for x,q in rows),
                  min(x for x,q in rows), max(x for x,q in rows), flush=True)
    kostka.cache_clear()
    predecessors.cache_clear()
print("Largest Q/P: ratio,n,r,k,alpha,P,Q,net,terms(g,bucket,K):", best)
```
