```python
from itertools import product
from functools import lru_cache
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np

def W_table(m):
    U = tuple(m[i] + m[i-1] for i in range(3))
    dtype = np.int64 if 3**sum(m) <= 2**63-1 else object
    w = np.zeros(tuple(n+1 for n in U), dtype=dtype)
    w[0, 0, 0] = 1
    for i, power in enumerate(m):
        for _ in range(power):
            new = w.copy()
            for axes in [(i,), (i, (i+1) % 3)]:
                src = tuple(slice(None, -1) if j in axes else slice(None) for j in range(3))
                dst = tuple(slice(1, None) if j in axes else slice(None) for j in range(3))
                new[dst] += w[src]
            w = new
    assert int(w.sum()) == 3**sum(m)
    return w, U

def weight(n, v, s):
    return comb(n, v)*comb(v, n+s) if 0 <= v <= n and 0 <= n+s <= v else 0

@lru_cache(None)
def weakest(n):
    # Of all arm weights positive at both neighbors, choose the one
    # minimizing h(n)^2 / (h(n-1) h(n+1)). Test with actual integers.
    best = None
    for v in range(2, n):
        for k in range(1, v):
            s = k-n
            a, b, c = (weight(j, v, s) for j in (n-1, n, n+1))
            if best is None or b*b*best[0]*best[2] < best[1]**2*a*c:
                best = (a, b, c, v, s)
    return best

def certificate(m, w, U, d, v, s):
    seq = []
    for t in range(U[0]+1):
        u = tuple(t+x for x in d)
        if all(0 <= u[i] <= U[i] for i in range(3)):
            seq.append((-t, int(w[u])*weight(u[1], v[1], s[1])*weight(u[2], v[2], s[2])))
    seq.sort()
    nonzero = [q for q, a in seq if a]
    print("CANDIDATE", dict(m=m, d=d, v=v, s1_s2=s[1:],
          C_exp=tuple(-m[i]+v[i]+d[(i+1)%3]-d[i-1] for i in range(3)),
          L_exp=tuple(-x for x in v),
          D0_slice=[(q,a) for q,a in seq if min(nonzero)<=q<=max(nonzero)]), flush=True)

counts = Counter()
best = {}
def record(key, a, b, c, data):
    num, den = b*b, a*c
    if key not in best or num*best[key][1] < best[key][0]*den:
        best[key] = (num, den, data, (a,b,c))

def test(m):
    w, U = W_table(m)
    counts["monomials"] += 1
    for d1 in range(-U[0], U[1]+1):
        for d2 in range(-U[0], U[2]+1):
            d = (0,d1,d2)
            lo, hi = max(0,-d1,-d2), min(U[0],U[1]-d1,U[2]-d2)
            line = [int(w[t,t+d1,t+d2]) for t in range(lo,hi+1)]
            support = [lo+i for i,x in enumerate(line) if x]
            if not support:
                continue
            counts["nonempty_W_diagonals"] += 1
            for left,right in zip(support,support[1:]):
                gap = right-left
                if gap > 1:
                    counts["W_internal_gaps"] += 1
                    # These minimal v's span the gap iff any arm weights can.
                    if gap <= min(left+d1, left+d2):
                        certificate(m,w,U,d,(0,gap,gap),(None,-left-d1,-left-d2))
                        return False
            for t in range(lo+1,hi):
                a,b,c = line[t-lo-1:t-lo+2]
                if not a*c:
                    continue
                counts["raw_triples"] += 1
                counts["raw_LC_failures"] += int(b*b < a*c)
                record("raw",a,b,c,(m,d,t))
                h,j = weakest(t+d1), weakest(t+d2)
                if h is None or j is None:
                    continue
                a,b,c = a*h[0]*j[0], b*h[1]*j[1], c*h[2]*j[2]
                counts["weighted_extremal_triples"] += 1
                v,s = (0,h[3],j[3]), (None,h[4],j[4])
                record("weighted",a,b,c,(m,d,t,v,s[1:]))
                if b*b < a*c:
                    certificate(m,w,U,d,v,s)
                    return False
    return True

cases = set(product(range(7), repeat=3))
for m in [(0,9,28),(1,1,40),(1,5,25),(2,9,24),(5,11,20),
          (10,10,10),(16,16,16),(22,22,22)]:
    cases.update(m[i:]+m[:i] for i in range(3))
for m in sorted(cases, key=lambda x:(sum(x),x)):
    if not test(m):
        break
else:
    print("All isolated fibers pass log-concavity and unimodality for all tested m.")
print(dict(counts))
for key,(num,den,data,triple) in best.items():
    print(key,"minimum exact curvature",Fraction(num,den),"parameters",data,
          "coefficients in increasing t (decreasing q)",triple)
```
