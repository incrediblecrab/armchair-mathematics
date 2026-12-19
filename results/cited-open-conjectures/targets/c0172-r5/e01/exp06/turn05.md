```python
from itertools import product
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

C = range(4)
O = list(product(C, repeat=3))  # (junction color, left color, right color)
F = {}
for w in C:
    f = {(a,b,a,b) for a,b in product(C, repeat=2)}
    for d in range(1,7):
        F[w,d] = f
        f = {(a,b,y,z) for a,b,x,y in f for z in C if len({x,w,z}) == 3}
    assert F[w,5] == F[w,6]

def masks(u,w):
    return [[sum(1 << (d-1) for d in range(1,6) if (b,R,M,c) in F[w,d])
             if len({u,w,L,R}) >= 3 else 0 for c,M,N in O] for b,L,R in O]

# Normalize the inner colors of I,Q,Y,Z to 0,2,1,2 for the outer test.
iq, qi, iy, yz = [masks(*a) for a in ((0,2),(2,0),(0,1),(1,2))]
rect = {}
for i,q in product(range(64), repeat=2):
    if not iq[i][q] or not qi[q][i]:
        continue
    for y in range(64):
        ss = iq[i][q] & iy[i][y]
        if ss:
            for z in range(64):
                s = ss & qi[z][i]
                t = qi[q][i] & yz[y][z]
                if s and t:
                    rect.setdefault((s,t), (i,q,y,z))

# Each rectangle supplies one fixed boundary certificate for every length
# pair it covers. Find a smallest collection whose union is the full grid.
keys = sorted((s,t) for s,t in rect if not any(
    (a,b) != (s,t) and (a&s) == s and (b&t) == t for a,b in rect))
wcnf = WCNF()
for s,t in product(range(5), repeat=2):
    clause = [h for h,(a,b) in enumerate(keys,1) if a & (1<<s) and b & (1<<t)]
    assert clause
    wcnf.append(clause)
for h in range(1,len(keys)+1):
    wcnf.append([-h], weight=1)
with RC2(wcnf) as solver:
    model = solver.compute()
    selected = [keys[h-1] for h in model if 1 <= h <= len(keys)]
    assert len(selected) == solver.cost
print("distinct nonempty rectangles:",len(rect),"maximal:",len(keys),
      "minimum certificates:",len(selected))
def lengths(mask):
    return tuple(i+1 for i in range(5) if mask & (1<<i))
covered = set()
for a,b in selected:
    i,q,y,z = rect[a,b]
    for s,t in product(lengths(a),lengths(b)):
        for f,g,u,w,d in ((i,q,0,2,s),(q,i,2,0,t),(i,y,0,1,s),
                          (y,z,1,2,t),(z,i,2,0,s)):
            B,L,R = O[f]
            D,M,N = O[g]
            assert len({u,w,L,R}) >= 3 and (B,R,M,D) in F[w,d]
        covered.add((s,t))
    print("s", lengths(a), "t", lengths(b), "I Q Y Z",
          *(''.join(map(str,O[h])) for h in (i,q,y,z)))
assert len(covered) == 25
```
