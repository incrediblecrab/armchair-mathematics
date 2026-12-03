```python
from collections import Counter
from itertools import combinations

E = 255
A, B, C, D = 3, 12, 48, 192
plus = (A|B, A|C, A|D, B|C, B|D)
minus = (A, B, C|D, A|B|C, A|B|D)
bases = [s for s in range(256) if s.bit_count() == 4 and s not in plus]
r = [max((s & b).bit_count() for b in bases) for s in range(256)]
def delta(f):
    return sum(f[s] for s in plus) - sum(f[s] for s in minus)
def hit(s, f):
    return int(bool(s & (E ^ f)))

# Expand r as a signed sum of the rank functions of linear forms
# supported on complements of flats. Invert 4-r(s) = sum_{f >= s} c[f].
c = {}
for s in sorted(range(256), key=int.bit_count, reverse=True):
    c[s] = 4-r[s]-sum(v for f,v in c.items() if s & f == s)
assert all(r[s] == sum(v*hit(s,f) for f,v in c.items()) for s in range(256))
flats = [f for f in range(256) if all(r[f|1<<i] > r[f] for i in range(8) if not f>>i&1)]
assert all(f in flats for f,v in c.items() if v)
print("bases, Delta(V), Delta(all-ones form), Delta(CD form):",
      len(bases), delta(r), delta([hit(s,0) for s in range(256)]),
      delta([hit(s,A|B) for s in range(256)]))
print("multiplicities (flat rank, size, signed coefficient):",
      sorted(Counter((r[f], f.bit_count(), c[f]) for f in flats if c[f]).items()))
print("total positive and negative degrees:",
      sum(max(v,0) for v in c.values()), sum(max(-v,0) for v in c.values()))

# Check that smooth coordinate boundary points give supporting forms
# for every hyperplane H, and that sums of these normals have the
# required support E\f for every negative-coefficient flat f.
H = [h for h in flats if r[h] == 3]
normals = {h:[sum(1 for b in bases if b>>i&1 and (b ^ (1<<i)) & ~h == 0)
              for i in range(8)] for h in H}
assert all(sum(1<<i for i,n in enumerate(v) if n) == E^h for h,v in normals.items())
for f,v in c.items():
    if v < 0:
        n = [sum(normals[h][i] for h in H if f & h == f) for i in range(8)]
        assert sum(1<<i for i,a in enumerate(n) if a) == E^f
print("supporting-normal support checks passed; rank-3 flats:",len(H))
```
