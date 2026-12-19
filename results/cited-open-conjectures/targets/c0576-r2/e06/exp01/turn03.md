```python
from itertools import combinations, permutations
from collections import Counter

E = 255
def mask(xs): return sum(1 << (x-1) for x in xs)
def pts(s): return tuple(i for i in range(1,9) if s >> (i-1) & 1)
lines = {mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def primal(s): return min(s.bit_count(),2) if s.bit_count() <= 2 or s in lines else 3
rk = [s.bit_count()-3+primal(E^s) for s in range(256)]
cl = [s | mask(i for i in pts(E^s) if rk[s | mask((i,))] == rk[s]) for s in range(256)]
F = [s for s in range(256) if cl[s]==s]
R = [s for s in F if rk[s]==3]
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

# Seek short exact certificates of the LP upper bound. Push each chosen
# flat R up to G=cl(A|R) using z(G)-z(A) >= z(R)-z(A&R).
# This follows by packing A and R on [A&R,G]. If the three residual sets
# G\A are disjoint, pack them on [A,E]. All overlaps A&R have zero height.
stats = Counter()
labeled = Counter()
uncovered = []
examples = {}
for k,(t,n) in enumerate(orbits):
    for A in sorted(F,key=lambda s:(rk[s],s)):
        if any(rk[A&r]>2 for r in t): continue
        gs = tuple(cl[A|r] for r in t)
        if any((g&h)!=A for g,h in combinations(gs,2)): continue
        assert A != E and all(A!=g!=E for g in gs)
        stats[rk[A]] += 1
        labeled[rk[A]] += n
        examples.setdefault(rk[A],(tuple(map(pts,t)),pts(A),tuple(map(pts,gs))))
        break
    else:
        uncovered.append(k)
print("short packing certificates by minimum anchor rank (orbits, labeled):",
      [(j,stats[j],labeled[j]) for j in sorted(stats)])
print("examples (R triple, A, G triple)",examples)
print("orbits requiring a different certificate",uncovered)
```
