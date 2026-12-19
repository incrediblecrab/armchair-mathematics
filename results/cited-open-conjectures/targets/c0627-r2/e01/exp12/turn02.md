```python
from itertools import combinations, permutations, product
from collections import Counter
from math import gcd
import numpy as np

# Dense rank 5: exhaust invertible F = u*J + (v-u)*M for every u<v
# and every binary 5x5 mask M. In particular q=3 includes EVERY F
# with all entries nonzero. M=0 cannot give a basis and is skipped.
r = 5
P = list(permutations(range(r)))
sign = [(-1)**sum(p[i] > p[j] for i in range(r) for j in range(i+1,r)) for p in P]
maps = [tuple(sum(((m >> p[i]) & 1) << i for i in range(r)) for m in range(32))
        for p in P]

def det01(rows):
    return sum(s for p,s in zip(P,sign) if all(rows[i] & (1 << p[i]) for i in range(r)))

# Row permutations relabel standard coordinates; column permutations relabel F counts.
# Both preserve all h-independent tests. An invertible F has five distinct rows.
seen, reps = set(), []
for rows in combinations(range(32), r):
    if rows in seen:
        continue
    orbit = {tuple(sorted(m[t] for t in rows)) for m in maps}
    seen.update(orbit)
    d, e = det01(rows), det01(tuple(31 ^ t for t in rows))
    if d or e:
        reps.append((rows, 120*len(orbit), d, e))
print("nontrivial row/column orbits retained:", len(reps), flush=True)

for q in (3,4,5):
    H = 5*(q-1)
    pairs = list(combinations(range(q),2))
    Y = np.array(list(product(range(q),repeat=r)), dtype=np.int16)
    sy = Y.sum(axis=1, dtype=np.int16)
    stats = {uv:Counter() for uv in pairs}
    orbit_stats = Counter()
    unresolved = []
    example = None
    for rows, weight, d, e in reps:
        M = np.array([[(t>>i)&1 for i in range(r)] for t in rows], dtype=np.int16)
        MY = Y @ M.T
        for u,v in pairs:
            # det(u*J+(v-u)*M) = (v-u)^4 * (v*det(M)+u*det(J-M)).
            if gcd((v-u)**4*(v*d+u*e),q) != 1:
                continue
            FY = u*sy[:,None] + (v-u)*MY
            # Exact bounded-integer feasibility: y ranges over [0,q-1]^5;
            # x is the unique bounded solution of x+Fy+a*1 = 0 modulo q.
            # The core (the two long atoms) is zero-sum of length 2H+2.
            # Complementing inside the core covers the other two mark choices.
            for a in (0,1):
                X = (-a-FY) % q
                L = sy + X.sum(axis=1,dtype=np.int16) + a
                for target in (5*q,H,H-3,H+2):
                    ix = np.flatnonzero(L == target)
                    if ix.size:
                        i = int(ix[0])
                        x,y = X[i],Y[i]
                        F = u + (v-u)*M
                        assert not np.any((x + F@y + a) % q)
                        assert int(sum(x)+sum(y)+a) == target
                        # A base-only 5q witness scales to EVERY lift of F
                        # modulo Q divisible by q, using counts (Q/q)*(x,y).
                        tag = "scales" if a == 0 and target == 5*q else f"a={a},L={target}"
                        if tag != "scales" and u and example is None:
                            example = (u,v,rows,tag,x.tolist(),y.tolist())
                        break
                else:
                    continue
                break
            else:
                tag = "needs_h"
                if len(unresolved) < 3:
                    unresolved.append((u,v,rows))
            stats[u,v][tag] += weight
            orbit_stats[tag] += 1
    for uv, counts in stats.items():
        print("q,pair",q,uv,"labeled F",sum(counts.values()),"certificates",dict(counts))
    print("q",q,"orbit certificates",dict(orbit_stats),"needs_h examples",unresolved,
          "first non-scaling full-support case (u,v,row masks,branch,x,y)",example,flush=True)
```
