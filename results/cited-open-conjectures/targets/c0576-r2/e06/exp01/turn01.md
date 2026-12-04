```python
from itertools import combinations, permutations
from collections import Counter

E = 255
def mask(xs):
    return sum(1 << (x-1) for x in xs)
def pts(s):
    return tuple(i for i in range(1,9) if s >> (i-1) & 1)
lines = {mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def primal(s):
    n = s.bit_count()
    return min(n,2) if n <= 2 or s in lines else 3
rk = [s.bit_count()-3+primal(E^s) for s in range(256)]
cl = [s | mask(i for i in pts(E^s) if rk[s | mask((i,))] == rk[s]) for s in range(256)]
F = [s for s in range(256) if cl[s]==s]
R = [s for s in F if rk[s]==3]
H = [s for s in F if rk[s]==4]
group = []
for a,b,c in permutations(range(1,8),3):
    if a^b == c: continue
    perm = [0,a,b,a^b,c,a^c,b^c,a^b^c,8]
    group.append({s:mask(perm[i] for i in pts(s)) for s in R})
triples = {t for t in combinations(R,3) if all(cl[i|j]==E for i,j in combinations(t,2))}
orbits = []
while triples:
    t = min(triples)
    o = {tuple(sorted(g[s] for s in t)) for g in group}
    assert o <= triples
    triples -= o
    orbits.append((t,len(o)))

# Necessary interval cuts: z(X)+z(Y) <= z(X meet Y)+z(X join Y).
# The residual mass outside X union Y can be taken nonnegative:
# interval atoms partition the difference, with nonnegative lower bounds
# once heights are monotone. Monotonicity itself follows here from [0,B].
pairs = [(x,y,x&y,cl[x|y]) for x,y in combinations(F,2) if x&y not in (x,y)]
def propagate(t):
    lo = {s:(6 if s==E else 3 if any(i&s==i for i in t) else 0) for s in F}
    hi = {s:(6 if rk[s]>=4 else 3 if s in t else 2 if rk[s]==3 else 0) for s in F}
    while True:
        old = (lo.copy(),hi.copy())
        for x,y,m,j in pairs:
            lo[m] = max(lo[m],lo[x]+lo[y]-hi[j])
            lo[j] = max(lo[j],lo[x]+lo[y]-hi[m])
            hi[x] = min(hi[x],hi[m]+hi[j]-lo[y])
            hi[y] = min(hi[y],hi[m]+hi[j]-lo[x])
            if any(lo[s]>hi[s] for s in (x,y,m,j)):
                return None
        if old==(lo,hi): return lo,hi

rows = []
for t,n in orbits:
    p = propagate(t)
    rows.append((t,n,p))
print("flats by rank",Counter(rk[s] for s in F),"group",len(group))
print("triples",sum(n for _,n in orbits),"orbits",len(orbits))
print("orbit counts (pair-cut propagation passes?)",Counter(p is not None for t,n,p in rows))
print("labeled counts", {b:sum(n for t,n,p in rows if (p is not None)==b) for b in (False,True)})
for k,(t,n,p) in enumerate(rows):
    if p:
        l,u=p
        print(k,tuple(''.join(map(str,pts(s))) for s in t),n,
              "free c/b",sum(l[s]!=u[s] for s in R),sum(l[s]!=u[s] for s in H),
              "forced positive c/b",dict(Counter(l[s] for s in R)),dict(Counter(l[s] for s in H)))
```
