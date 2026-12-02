```python
from itertools import product, combinations
from collections import Counter
from functools import lru_cache

F = tuple(product(range(3), repeat=2))
b = (1, 0)
det = lambda p,q: (p[0]*q[1] - p[1]*q[0]) % 3

@lru_cache(None)
def dev(n,k):
    # Exact attainable integer sum when k of n sites have h != 0.
    z = {0}
    for i in range(n):
        step = 1 if i < k else 2
        z = {a+d for a in z for d in (-step,0,step)}
    return frozenset(z)

def guaranteed(n,rep_nonzero):
    ks = range(1,n+1) if rep_nonzero else range(n)
    return frozenset.intersection(*(dev(n,k) for k in ks))

# With TWO active v-groups there is a stronger simultaneous bound:
# select one nonzero u from each, linearly independent across the pair.
# This is possible because V^T U=-I, and all other groups have u=0.
# For either epsilon the two representative h-values can be prescribed
# independently, even AFTER the desired deviation in each group is chosen.
free = {n: guaranteed(n,False) | guaranteed(n,True) for n in (1,2,3)}
print("two independent representatives: guaranteed group deviations",
      {n:sorted(ds) for n,ds in free.items()})

def feasible(groups,target):
    states = {(0,0,0)}
    for (x,y),ds in groups:
        states = {(l+d,(a+d*x)%3,(c+d*y)%3)
                  for l,a,c in states for d in ds}
    return target in states

# Repeat the entire A=0 geometry check, not just the previously undecided
# cases. If two v-values on a horizontal level involving an active site
# differ, the marked opposite-deviations pair already works. Otherwise
# each active level has only one occupied v-value. Discard triples from
# each group, retaining a designated representative in each active group.
stats = Counter()
hard = []
for k in (2,3):
    for levels in combinations(range(3),k):
        for xs in product(range(3),repeat=k):
            act = tuple(zip(xs,levels))
            if not any(det(p,q) for p,q in combinations(act,2)):
                continue
            ina = tuple(v for v in F if v[1] not in levels)
            for ms in product(range(1,4),repeat=k):
                # For three groups, choose representatives not all
                # parallel and t avoiding the three affine zero lines.
                base = [(v,free[n] if k==2 else guaranteed(n,True))
                        for v,n in zip(act,ms)]
                for ns in product(range(3),repeat=len(ina)):
                    if (sum(ms)+sum(ns))%3 != 1:
                        continue
                    others = [(v,n) for v,n in zip(ina,ns) if n]
                    s = tuple(sum(v[i]*n for v,n in list(zip(act,ms))+others)%3
                              for i in (0,1))
                    stats[k,"geometries"] += 1
                    if feasible(base+[(v,dev(n,0)) for v,n in others],(1,*s)):
                        stats[k,"unmarked"] += 1
                        continue
                    stats[k,"need_marker"] += 1
                    for ks in product(*(range(n+1) for v,n in others)):
                        gm = base+[(v,dev(n,j)) for (v,n),j in zip(others,ks)]
                        if feasible(gm,(0,*b)):
                            stats[k,"marked_patterns_repaired"] += 1
                        else:
                            hard.append((act,ms,others,ks,s))
print("A=0 complete refined coverage:",dict(stats))
print("unresolved:",len(hard),hard[:12])
```
