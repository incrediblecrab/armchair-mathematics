```python
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import comb

# Verify the reduction from continuous chord constraints to the finite LP.
# Represent an affine time function on a triangle by its three vertex values.
types = [(3,0,0,0),(2,1,0,0),(1,1,1,0),(2,0,0,0),(1,1,0,0),(1,0,0,0)]
expected = {
    "E": {(2,2,0,0,0,0),(0,0,0,2,1,0),(0,0,0,0,0,2),
          (0,2,1,0,0,0),(0,0,0,0,2,0),(0,0,0,0,0,1),
          (0,2,0,0,0,0),(0,0,0,1,0,0),(1,0,0,0,0,0),
          (0,0,2,0,0,0),(0,0,0,0,1,0),(0,1,0,0,0,0)},
    "M": {(0,0,0,0,4,0),(0,1,1,0,0,1),(0,0,0,2,0,0),
          (1,0,0,0,0,0),(0,0,0,0,2,0),(0,1,0,0,0,0)}
}

def triangles(fam):
    for i,j in product(range(4),repeat=2):
        A,B,C,D = (i,j),(i+1,j),(i,j+1),(i+1,j+1)
        pair = ((A,B,D),(A,D,C)) if fam=="M" and (i+j)%2==0 else ((A,B,C),(B,D,C))
        for tri in pair:
            if all(x+y <= 4 for x,y in tri):
                yield tri

def params(fam,p):
    x,y = map(Q,p)
    if fam=="E":
        end = 4-x-y
        return end, (0,end,x,y), (1,-1,0,0)
    end = (4-x-y)/2
    return end, (0,x,end,end+y), (1,1,-1,-1)

for fam in ["E","M"]:
    rows = set()
    segments = 0
    tris = list(triangles(fam))
    assert len(tris)==16
    for tri in tris:
        data = [params(fam,p) for p in tri]
        end = tuple(d[0] for d in data)
        slopes = data[0][2]
        zero = (Q(0),)*3
        times = {zero,end}
        for j,s in enumerate(slopes):
            if s:
                for k in range(5):
                    times.add(tuple(Q(k-d[1][j])/s for d in data))
        times = sorted(times,key=sum)
        # Componentwise order proves no change of breakpoint order ANYWHERE
        # on the triangle, not just at the barycenter used for sorting.
        assert all(all(a <= b for a,b in zip(L,R)) for L,R in zip(times,times[1:]))
        chord = times[times.index(zero):times.index(end)+1]
        vertex_rows = [[Q(0)]*6 for _ in tri]
        for L,R in zip(chord,chord[1:]):
            segments += 1
            floors = []
            for j,s in enumerate(slopes):
                vals = [d[1][j]+s*t for i,d in enumerate(data) for t in (L[i],R[i])]
                k = sum(vals,Q(0))//6
                # These six inequalities at each end of the range prove
                # the whole segment prism stays in the closure of this cell.
                assert 0<=k<4 and k<=min(vals) and max(vals)<=k+1
                assert 6*k < sum(vals) < 6*(k+1)
                floors.append(k)
            cell = types.index(tuple(sorted(floors,reverse=True)))
            for i in range(3):
                vertex_rows[i][cell] += (R[i]-L[i])*(1 if fam=="E" else 2)
        for row in vertex_rows:
            assert all(x.denominator==1 for x in row)
            if any(row):
                rows.add(tuple(map(int,row)))
    assert rows==expected[fam], (rows-expected[fam],expected[fam]-rows)
    print(fam, "triangles:",len(tris),"affine chord segments:",segments,
          "distinct nonzero one-sided vertex rows:",len(rows))

# Inclusion-exclusion for the volume of each open cell, in units vol(T)/64:
# subtract translations where one or more of the four local coordinates exceed 1.
vol = Counter()
for k in product(range(4),repeat=4):
    q = 4-sum(k)
    n = sum((-1)**j*comb(4,j)*max(q-j,0)**3 for j in range(5))
    if n:
        vol[tuple(sorted(k,reverse=True))] += n
assert [vol[t] for t in types]==[4,12,4,16,24,4]
print("Exact cell-volume vector:",[vol[t] for t in types])
```
