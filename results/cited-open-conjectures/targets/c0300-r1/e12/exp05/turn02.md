```python
from fractions import Fraction
from itertools import pairwise

paths = [(0,1,2,3,4,0), (4,5,6,0), (6,7,8,1),
         (8,9,10,2), (9,11,12,13,10)]
edges = [e for p in paths for e in pairwise(p)]
L, R = (12,13,3), (11,7,5)
masks = dict(U=10580, V=5194, A=3369, B=8869, C=4754, D=8850, E=4773)
def independent(m):
    return all(not ((m >> a) & (m >> b) & 1) for a,b in edges)
def port(m, vs):
    return sum(((m >> v) & 1) << j for j,v in enumerate(vs))
def fits(x,y):
    return not (port(masks[x], R) & port(masks[y], L))

assert all(independent(m) for m in masks.values())
for x,m in masks.items():
    print(x, [v for v in range(14) if m >> v & 1])

head = ("UUU","VVV","ABC","BCA","CAB")
tail = ("UU","VV","AD","DA","EE")
for h,t in zip(head,tail):
    for x,y in [*pairwise(h), *pairwise(t), (h[-1],h[0]),
                (h[-1],t[0]), (t[-1],t[0]), (t[-1],h[0])]:
        assert fits(x,y)
for col in (*zip(*head), *zip(*tail)):
    assert all(sum((masks[x] >> v) & 1 for x in col) == 2 for v in range(14))

# Unit weight on the original pentagon; all 64 entries certified directly.
local = [m for m in range(1<<14) if independent(m)]
M = [[max((m & 31).bit_count() for m in local
          if not (port(m,L) & s) and port(m,R)==t)
      for t in range(8)] for s in range(8)]
assert all(x==2 for row in M for x in row)

for k in (3,5,7):
    rows = [h+t*((k-3)//2) for h,t in zip(head,tail)]
    assert all(fits(row[i-1],row[i]) for row in rows for i in range(k))
    print("k, five equiprobable rows, normalized A, threshold:",
          k, rows, Fraction(2*k,5), Fraction(3*k,8))
```
