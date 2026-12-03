```python
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from pysat.solvers import Glucose4

# Test the stronger fixed threshold L < 5/2, regardless of the exact mass.
# Minimal blocks have size <=2. From a half-integral extreme packing of
# mass >5, delete a unit component or replace an odd half-cycle by its
# floor-length matching while the remaining mass is >5. Terminal mass is
# 11/2, or 6 entirely in unit components. At most two are singletons.
R = F(5, 2)

def components(left, low=2):
    if left == 0:
        yield ()
    for k in range(low, left+1):
        if k == 2 or k % 2:
            for tail in components(left-k, k):
                yield (k,) + tail

groups = defaultdict(list)
for u in range(3):
    for parts in list(components(11-2*u)) + [(2,)*(6-u)]:
        k = u
        edges = [1 << i for i in range(u)]
        for t in parts:
            edges.extend((1 << (k+i)) | (1 << (k+(i+1)%t))
                         for i in range(1 if t == 2 else t))
            k += t
        ass = [-1] + [e+1 for e in edges] + [-(1+(1<<i)) for i in range(u,k)]
        groups[k].append(((u, parts), ass))

def profiles(n):
    lo, hi = 1/R, R
    cuts = {lo, hi}
    for a in range(n+1):
        for b in range(1,n+1-a):
            if a >= R: continue
            for z in [(R-a)/b, b/(R-a)]:
                if lo < z < hi:
                    cuts.add(z)
    cuts = sorted(cuts)
    P = {}
    for h,k in zip(cuts,cuts[1:]):
        q = (h+k)/2
        D = tuple(max((a for a in range(n+1-b)
                       if a+b*q < R*(q if v else 1)), default=-1)
                  for v in (0,1) for b in range(n+1))
        P[D] = q
    return [(D,q) for D,q in P.items()
            if not any(z != D and all(i<=j for i,j in zip(D,z)) for z in P)]

@lru_cache(None)
def templates(n,h,D):
    # A template is a minimal forbidden star (center value and neighbors
    # of the opposite value). Number the up and down directions separately.
    out = []
    for v in (0,1):
        lim = D[v*(n+1):(v+1)*(n+1)]
        for b in range(h+1):
            a = max(0,lim[b]+1)
            if a > n-h or (b and a > lim[b-1]):
                continue
            for A in combinations(range(n-h),a):
                for B in combinations(range(n-h,n),b):
                    out.append((v,A+B))
    return out

def add_layer(S,n,h,D):
    pats = templates(n,h,D)
    for bits in combinations(range(n),h):
        x = sum(1<<i for i in bits)
        order = [i for i in range(n) if not (x>>i)&1] + list(bits)
        adj = [1+(x^(1<<i)) for i in order]
        neg = [-i for i in adj]
        for v,idx in pats:
            nbr = adj if v else neg
            S.add_clause([-(x+1) if v else x+1]+[nbr[i] for i in idx])

for n, group in sorted(groups.items()):
    print("n", n, "supports", [g for g,_ in group], flush=True)
    for D,q in profiles(n):
        live = list(group)
        ruled = Counter()
        with Glucose4() as S:
            S.add_clause([1<<n, -(1<<n)])
            for h in range(n+1):
                add_layer(S,n,h,D)
                remaining = []
                for key,ass in live:
                    S.conf_budget(18000)
                    ans = S.solve_limited(assumptions=ass)
                    if ans is False:
                        ruled[h] += 1
                    elif h == n and ans is True:
                        m = S.get_model()
                        t = sum(1<<x for x in range(1<<n) if m[x]>0)
                        rows = [set(),set()]
                        for x in range(1<<n):
                            v = (t>>x)&1
                            dirs = [i for i in range(n) if ((t>>(x^(1<<i)))&1)!=v]
                            b = sum((x>>i)&1 for i in dirs)
                            rows[v].add((len(dirs)-b,b))
                        L = max((a+b*q)/(q if v else 1)
                                for v in (0,1) for a,b in rows[v])
                        assert L < R
                        print("RELAXED SAT",n,key,"q",q,"L",L,"rows",rows,
                              "table",hex(t),flush=True)
                    else:
                        remaining.append((key,ass))
                live = remaining
                if not live:
                    break
        print("q",str(q),"UNSAT by center weight",dict(ruled),
              "unresolved",[key for key,_ in live],flush=True)
```
