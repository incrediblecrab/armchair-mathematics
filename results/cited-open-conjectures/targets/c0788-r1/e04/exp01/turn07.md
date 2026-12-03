```python
from collections import Counter
from itertools import product
from math import comb

# Independent coverage audit: count affine profile orbits by Burnside's lemma,
# without using the search's size ordering or stabilizer recursion.
P = list(product(range(3), repeat=2))
cycle_types = Counter()
for a,b,c,d in product(range(3), repeat=4):
    if (a*d-b*c) % 3 == 0:
        continue
    for u,v in P:
        perm = {p: ((a*p[0]+b*p[1]+u)%3, (c*p[0]+d*p[1]+v)%3) for p in P}
        todo = set(P)
        lengths = []
        while todo:
            p = next(iter(todo))
            n = 0
            while p in todo:
                todo.remove(p)
                n += 1
                p = perm[p]
            lengths.append(n)
        cycle_types[tuple(sorted(lengths))] += 1
assert sum(cycle_types.values()) == 432

def orbit_counts(cap):
    totals = Counter()
    for cycles,mult in cycle_types.items():
        D = {(0,0): 1}
        for L in cycles:
            E = Counter()
            for (s,k),v in D.items():
                for h in range(min(cap,(29-s)//L)+1):
                    E[s+L*h,k+L*(h>0)] += v
            D = E
        for k in range(10):
            totals[k] += mult*D.get((29,k),0)
    assert all(v%432==0 for v in totals.values())
    return [totals[k]//432 for k in range(10)]

initial = [0,0,9,68,300,819,1002,607,151,25]
pattern = [0,0,2,68,792,5660,18249,27999,17685,4161]
residual = [0,0,0,0,0,0,513,4009,7380,3879]
all_profiles = orbit_counts(25)
assert all_profiles == [a+b+c for a,b,c in zip(initial,pattern,residual)]
assert orbit_counts(16) == [a-b for a,b in zip(all_profiles,initial)]
assert orbit_counts(8)[7:] == [10859,12505,5116]
print("Independent orbit counts by support 0..9:", all_profiles)
print("Total / single-fiber / forced pattern / histogram stage:",
      sum(all_profiles), sum(initial), sum(pattern), sum(residual))

# Boundary control directly in C_15^2, without CRT, sumset estimates, or symmetry.
def counts(A):
    assert len(set(A)) == len(A)
    D = [Counter() for _ in range(16)]
    D[0][0,0] = 1
    for i,(a,b) in enumerate(A,1):
        for j in range(min(i,15),0,-1):
            for (x,y),v in D[j-1].items():
                D[j][(x+a)%15,(y+b)%15] += v
    assert all(sum(d.values()) == comb(len(A),j) for j,d in enumerate(D))
    return D

B = [(x,y) for x in range(1,15) for y in (0,1)]
D = counts(B)
ext = {w:D[15][0,0]+D[14][-w[0]%15,-w[1]%15]
       for w in product(range(15),repeat=2) if w not in B}
assert D[15][0,0] == 0 and len(ext) == 197
assert counts(B+[(0,0)])[15][0,0] == ext[0,0] == 1
print("28-point B: D15(0) =", D[15][0,0])
print("All 197 one-point extensions: zero-free =", sum(v==0 for v in ext.values()),
      "; min/max D15(0) =", min(ext.values()), max(ext.values()))
```
