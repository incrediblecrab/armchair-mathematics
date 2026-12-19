```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt

def fourth_root(n):
    r = isqrt(isqrt(n))
    return r if r**4 == n else None

def twist_key(u, v):
    g = gcd(u, v)
    s = next(k for k in range(isqrt(g), 0, -1) if g % (k*k) == 0)
    return u//(s*s), v//(s*s)

# At an outer kernel root the two distances are p and L. The first
# quotient splits iff L/p is a square. Writing p=h*m^2,L=h*n^2
# with coprime m,n, the nondual outer kernel in the middle model
# has B=4*h^2*m*n*(m+n)^2. The inner kernel has B<0. Hence a split
# final quotient requires L/p to be a fourth power.
def split_paths(u, v):
    L = u+v
    for side,p in (("left",u),("right",v)):
        h = gcd(L,p)
        m,n = fourth_root(p//h),fourth_root(L//h)
        if m is None or n is None:
            continue
        lo,hi = h*(n-m)**4,h*(n+m)**4
        U,V = (hi-lo,lo) if side == "left" else (lo,hi-lo)
        yield side,(m,n),twist_key(U,V)

short_counts = Counter()
short_models = defaultdict(set)
indexed = defaultdict(list)
paths = []
for d in range(3,70):
    for b,c in combinations(range(1,d),2):
        u,v = d*(c-b),b*(d-c)
        src = twist_key(u,v)
        indexed[src].append((0,b,c,d))
        if d<=17:
            for side,p in (("left",u),("right",v)):
                h = gcd(u+v,p)
                P,L = p//h,(u+v)//h
                for degree,ok in ((2,isqrt(P)**2==P and isqrt(L)**2==L),
                                  (4,fourth_root(P) is not None and fourth_root(L) is not None)):
                    if ok:
                        short_counts[degree]+=1
                        short_models[degree].add(src)
        for side,ratio,dst in split_paths(u,v):
            paths.append((d,(0,b,c,d),src,side,ratio,dst))

print("short normalized shape/kernel choices and distinct source models admitting split 2- and 4-quotients:",
      [(k,short_counts[k],len(short_models[k])) for k in (2,4)])
print("short split 4-paths before target lookup:")
for row in paths:
    if row[0]<=17:
        print(row, "target placements", sum(70-z[-1] for z in indexed.get(row[-1],())))
print("all split 4-paths through source span 69:",len(paths))
if paths:
    print("minimum source span and first witness:",min(paths))
joined = [r for r in paths if r[2]!=r[-1] and r[-1] in indexed]
print("all nonisomorphic joined normalized source/kernel choices:",len(joined))
if joined:
    r = min(joined)
    print("least joined source span, source path, one target:",r[0],r,min(indexed[r[-1]],key=lambda z:(z[-1],z)))
print("joined with source span <=17:",sum(r[0]<=17 for r in joined))
```
