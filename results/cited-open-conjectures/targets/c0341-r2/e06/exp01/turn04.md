```python
from itertools import combinations, product, permutations
from collections import Counter

# Independent fixed-point check using actual colors (no orbit lifts).
# Type d has shortest even/odd lengths (2d, 7-2d).
def metric(t):
    return sum(t) <= 7 and 2*max(t) <= sum(t)

D = (1, 2, 3)
types = [t for t in product(D, repeat=3) if metric(t)]
C = [frozenset(c) for c in combinations(range(1, 6), 2)]
rows = list(product(C, repeat=3))
pairs = ((0,1), (0,2), (1,2))
base = {t: {r for r in rows if all(
    d-1 <= 2-len(r[i] & r[j]) <= d for (i,j),d in zip(pairs,t))}
    for t in types}

spokes = {t: [(i,j,k) for i,j,k in product(D,repeat=3)
              if metric((t[0],i,j)) and metric((t[1],i,k))
              and metric((t[2],j,k))] for t in types}
def centers(S,t,r,s):
    a,b,c = r
    i,j,k = s
    return {x for x in C if (a,b,x) in S[t[0],i,j]
            and (a,c,x) in S[t[1],i,k] and (b,c,x) in S[t[2],j,k]}

S = base
while True:
    U = {t:{r for r in S[t] if all(centers(S,t,r,s) for s in spokes[t])}
         for t in types}
    print("actual ordered triples removed:",sum(len(S[t]-U[t]) for t in types))
    if U == S: break
    S = U

def key(r):
    return tuple(sorted(sum(1<<j for j,c in enumerate(r) if i in c)
                        for i in range(1,6)))
def show(r):
    return tuple("".join(map(str,sorted(c))) for c in r)
for t in sorted(t for t in types if t==tuple(sorted(t))):
    lost = {}
    for r in sorted(base[t]-S[t], key=show):
        lost.setdefault(key(r), r)
    print("boundary types",t,"surviving orbits",len({key(r) for r in S[t]}),
          "excluded (colors, blocking spokes)",
          [(show(r),next(s for s in spokes[t] if not centers(base,t,r,s)))
           for r in lost.values()])

# Return a compact, reproducible rule: list all excluded (type, triple)
# classes modulo simultaneous permutation of boundary vertices and palette.
def canon(t,r):
    d=dict(zip(pairs,t))
    return min((tuple(d[tuple(sorted((p[i],p[j])))] for i,j in pairs),
                key(tuple(r[i] for i in p))) for p in permutations(range(3)))
bad = {canon(t,r) for t in types for r in base[t]-S[t]}
print("exception classes (ab,ac,bc; sorted five membership masks):",sorted(bad))
print("nonempty extension check: minimum possible actual center colors",
      min(len(centers(S,t,r,s)) for t in types for r in S[t] for s in spokes[t]))
```
