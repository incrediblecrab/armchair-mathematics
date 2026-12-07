```python
from itertools import combinations
from collections import Counter

E = 255
pc = int.bit_count
sub = lambda f,g: (f & g) == f
line = sum(1 << (i-1) for i in (1,6,7,8))
lines = {line}
for i,j in combinations(range(1,8),2):
    m = sum(1 << (k-1) for k in (i,j,i^j))
    if not sub(m,line):
        lines.add(m)
for i in range(1,8):
    m = 128 | (1 << (i-1))
    if not sub(m,line):
        lines.add(m)

def primal(m):
    if pc(m) < 2:
        return pc(m)
    return 2 if any(sub(m,l) for l in lines) else 3

r = [pc(m)-3+primal(E^m) for m in range(256)]
flats = [m for m in range(256)
         if all(r[m|b]>r[m] for b in (1<<j for j in range(8)) if not m&b)]
def cl(m):
    return next(f for f in sorted(flats,key=pc) if sub(m,f))
var = [f for f in flats if sub(12,f) and r[f] in (3,4) and f not in (31,158)]
print("flat counts",sorted(Counter(r[f] for f in flats).items()),
      "closures",[(m,cl(m)) for m in (3,12,15,29)])
print("variable rank 3 and their hyperplanes:",
      [(f,[g for g in flats if r[g]==4 and sub(f,g)]) for f in var if r[f]==3])
print("variable hyperplanes:",[f for f in var if r[f]==4])
print("covers of 12 and 30:",[(p,[f for f in flats if r[f]==r[p]+1 and sub(p,f)]) for p in (12,30)])
print("rank-2 subflats of fixed hyperplanes:",
      [(f,[g for g in flats if r[g]==2 and sub(g,f)]) for f in (31,158)])
```

