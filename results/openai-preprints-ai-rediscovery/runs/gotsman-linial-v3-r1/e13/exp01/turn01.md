```python
from collections import defaultdict
from fractions import Fraction
from math import sqrt

# Energies are in units of 1/4 at every depth. Fix the marked leaf to +1:
# global spin reversal preserves both quadratic energies, so their joint law
# is unchanged. The flipped subtree sum is always s-2.
H = 5
rows = defaultdict(list)

def extend(U, M, signs, a):
    h = len(signs)
    n = 1 << h
    N = 1 << (n - 1)
    mass, start, end = defaultdict(int), defaultdict(int), defaultdict(int)
    V, L = defaultdict(int), defaultdict(int)
    for (s, q, delta), c in M.items():
        for (u, r), b in U.items():
            w = c*b
            x = q+r+a*s*u
            d = delta-2*a*u
            y = x+d
            mass[x] += w
            if x != y:
                lo, hi = (x,y) if x < y else (y,x)
                start[lo] += w
                end[hi] += w
            if h < H:
                L[s+u,x,d] += w

    assert sum(mass.values()) == N
    gap = 0
    best_tie = best_gap = (Fraction(0), None)
    for x in sorted(mass):
        strict = gap-end[x]
        incident = start[x]+end[x]
        assert strict >= 0 and incident % 2 == 0
        # The ordered pair is exchangeable (flip the marked bit, then negate
        # all spins). Thus exactly half of incident pairs exit into the tie.
        den = 2*(N-mass[x])+incident
        if den:
            v = Fraction(2*strict+incident,den)
            if v > best_tie[0]:
                best_tie = v,x
        gap = strict+start[x]
        v = Fraction(gap,N)
        if v > best_gap[0]:
            best_gap = v,x
    assert gap == 0
    rows[h].append((signs,best_tie,best_gap))
    if h < H:
        for (s,q),c in U.items():
            for (u,r),b in U.items():
                V[s+u,q+r+a*s*u] += c*b
        assert sum(V.values()) == 2*N and sum(L.values()) == N
        weight = 4 >> (h//2)
        for sig in (1,-1):
            extend(V,L,signs+("+" if sig==1 else "-"),sig*weight)

# Simultaneously negating every level weight reflects all energies, so only
# schedules beginning in + need be enumerated.
extend({(-1,0):1,(1,0):1},{(1,0,0):1},"+",4)
for h, data in sorted(rows.items()):
    scale = sqrt(1 << h)/2
    print("depth",h,"schedules",len(data))
    for j,label in [(1,"tie"),(2,"gap")]:
        best = max(row[j][0] for row in data)
        print(label,"max ratio",best,"normalized",round(scale*float(best),9),
              "witnesses (signs, energy or left endpoint in quarter units)",
              [(row[0],row[j][1]) for row in data if row[j][0]==best])
    ranked = sorted((max(t[0],g[0]),s) for s,t,g in data)
    print("range of optimized normalized scores",
          tuple(round(scale*float(v),9) for v,_ in (ranked[0],ranked[-1])))
```
