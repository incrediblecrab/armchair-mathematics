```python
from itertools import product
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix as DM

def add(k, j, s):
    return tuple(x + (s if i == j else 0) for i, x in enumerate(k))

def stack(rows, n):
    return DM({i: {j: ZZ(1) for j in row} for i, row in enumerate(rows)},
              (len(rows), n), ZZ)

def test(t):
    m, b, r = 2*t+1, (7*t+2)//2, (0,t,2*t)
    def caps(k):
        return tuple(x+m*y for x,y in zip(r,k))
    def box(w):
        return product(*(range(v+1) for v in w))

    # Order the mixed 12,13 sources first, and leave the pure 22,33 last.
    ks = [(1,1,0),(1,0,1),(2,0,0),(0,1,1),(0,2,0),(0,0,2)]
    source = [(k,v) for k in ks for v in box(caps(k)) if sum(v)==b]
    idx = {p:i for i,p in enumerate(source)}
    n = len(idx)
    rows = []
    for k in [(0,1,0),(0,0,1),(1,0,0)]:
        for u in box(caps(k)):
            h = b-sum(u)
            if 0 <= h <= m:
                rows.append([idx[add(k,j,1),add(u,j,h)] for j in range(3)])
    H = stack(rows,n).nullspace().transpose()
    targets = [u for u in box(r) if 0 <= b-sum(u) <= 2*m]
    Y = []
    for j in range(3):
        pure = add((0,0,0),j,2)
        Y.append(stack([[idx[pure,add(u,j,b-sum(u))]] for u in targets],n)*H)
    isolated = tuple(y.rank() for y in Y)
    R = (Y[0]+Y[1]+Y[2]).rank()
    # The joint image bounds the entire pencil, not just its evaluations.
    joint = Y[0].hstack(Y[1],Y[2]).rank()
    print((t,m,b,n,len(rows),H.shape[1],isolated,R,joint,H.shape[1]-R),flush=True)

print("t,m,b,source,order-m rows,dim H,isolated ranks,R,joint image,classical nullity")
for t in range(1,7):
    test(t)
```
