```python
from math import isqrt
from functools import lru_cache

S = 10**18

@lru_cache(None)
def weight(p):
    return isqrt(S*S // p)  # floor(S/sqrt(p)), exactly

def randic(k, t, s, c, clique):
    # s exclusive labels, c shared labels. Count actual edges by degree pair.
    n = (k-s-c, s, c)
    d = (k-1, k-1+t, k-1+2*t)
    H = s + 2*c + clique*(2*t-1)
    lo = m = 0
    for i in range(3):
        for j in range(i, 3):
            e = n[i]*(n[i]-1) if i == j else 2*n[i]*n[j]
            lo += e*weight(d[i]*d[j])
            m += e
        e = 2*t*i*n[i]
        lo += e*weight(d[i]*H)
        m += e
    e = clique*t*(2*t-1)
    return lo + e*weight(H*H), lo + e*weight(H*H) + m + e

def root_floor(k, t, s, diff, clique):
    gamma = 1-clique
    def f(z):
        return (z-k*S)*(z*(z-gamma*S)-t*s*S*S)-t*diff**2*S**3
    l, h = k*S, (2*k+2*t)*S
    assert f(l) < 0 < f(h)
    while h-l > 1:
        z = (l+h)//2
        if f(z) <= 0:
            l = z
        else:
            h = z
    return l

best = {}
totals = [0, 0]
interior_checks = interior_unresolved = 0
for k in range(2, 41):
    for t in [*range(1,21), 32, 64, 128, 512, 4096]:
        for clique in (0, 1):
            for s in range(1, k+1):
                for shared in (False, True):
                    # At fixed s,c the largest feasible a-b is worst:
                    # R is unchanged, and the unique root above k increases.
                    cs = range(1, k-s+1) if shared else range(1)
                    diff = s if shared else s-2
                    if not cs or diff <= 0:
                        continue
                    rows = [(*randic(k,t,s,c,clique), c) for c in cs]
                    totals[clique] += len(rows)*((s+1)//2 - int(not shared))
                    if len(rows) >= 3:
                        interior_checks += 1
                        interior_unresolved += (
                            min(row[0] for row in rows[1:-1])
                            <= min(rows[0][1], rows[-1][1])
                        )
                    L, U, c = min(rows)
                    x = root_floor(k,t,s,diff,clique)
                    if L <= x+1:
                        print("NONPOSITIVE_OR_UNRESOLVED",
                              (k,t,s,c,diff,clique), "R bounds / S:", L,U,
                              "root bounds / S:", x,x+1, flush=True)
                        raise SystemExit
                    rec = (L-x-1, U-x, (k,t,s,c,diff,clique))
                    key = (clique, shared)
                    if key not in best or rec < best[key]:
                        best[key] = rec

print("scale", S, "certified parameter tuples [independent, clique]", totals)
print("smallest certified gap lower bound, same tuple upper bound, tuple (k,t,s,c,a-b,clique):")
for key, rec in sorted(best.items()):
    print(key, rec)
print("positive-overlap slices with interior points:", interior_checks,
      "not certified to minimize at an endpoint:", interior_unresolved)
```
