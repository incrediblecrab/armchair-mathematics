```python
from pathlib import Path
exec(Path("/tmp/a10_zslice_ecq1mdpu/experiment.py").read_text())
from itertools import combinations

E = T + ((0,1),)
B = sp.zeros(10)
for u,v,w in combinations(range(12),3):
    sides = ((u,v),(v,w),(u,w))
    if all(e in known for e in sides):
        for e,f in zip(sides,sides[1:]+sides[:1]):
            if e in E and f in E:
                j,k = E.index(e),E.index(f)
                B[j,k] += 1
                B[k,j] -= 1
D = B[:,:9]
print("old kernel:",B[:9,:9].nullspace(), "new z row:",list(D[9,:]),flush=True)
rows = list(D.T.rref()[1])
inv = D[rows,:].inv()
for e,s in zip(F,S):
    ref = sp.Matrix(next(iter(s)))
    heights = []
    for u in s:
        delta = sp.Matrix(u)-ref
        h = inv*delta[rows,:]
        assert D*h == delta
        heights.append(tuple(map(int,h)))
    low = tuple(map(min,zip(*heights)))
    ideals = [tuple(i for i,(a,b) in enumerate(zip(h,low)) if a-b) for h in heights]
    assert all(a-b in (0,1) for h in heights for a,b in zip(h,low))
    print("factor",e,"height sets (T zero-based)",sorted(ideals,key=lambda x:(len(x),x)),flush=True)

search(7,8)
```
