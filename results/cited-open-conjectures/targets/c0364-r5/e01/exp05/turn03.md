```python
from itertools import product, combinations
from functools import cache
from collections import Counter
from math import gcd
import numpy as np

sig = np.array([q for q in product(range(-3,4), range(3), *([range(-4,11)]*3))
                if min(q[2:]) <= 6 and q[4]+abs(q[0])-q[0] >= 0
                and q[3]+abs(q[0])+q[0] >= 0], dtype=np.int64)

# Scale-one polytope in v=(i,j,h,l,y), with k=1-i-j and n=1-h-l.
# H v <= b; the rows encode the strip simplices, the two interlacings,
# and the lower and upper endpoints for y, respectively.
H = np.array([
    [-1,0,0,0,0], [0,-1,0,0,0], [1,1,0,0,0],
    [0,0,-1,0,0], [0,0,0,-1,0], [0,0,1,1,0],
    [1,0,0,0,0], [0,1,0,0,0], [-1,-1,0,0,0],
    [1,-1,1,0,0], [1,2,0,1,0], [-1,-1,-1,-1,0],
    [0,-1,0,-1,-1], [0,1,0,1,-1],
    [0,0,0,0,1], [1,1,1,1,1], [1,0,1,0,1]
], dtype=np.int64)
def rhs(sig):
    p,c,u,v,w = sig.T
    P = abs(p)
    g1,g2 = w+P-p,v+P+p
    z = 0*p
    return np.column_stack((z,z,z+1,z,z,z+1,g1,g2,c-1,g1,g2+1,c-2,
                            P-p,P+p,u,v+2,w))

def f1(sig):
    # Every feasible y is in [-2,8] for these signatures.
    b = rhs(sig)
    f = np.zeros(len(sig), dtype=np.int64)
    one = [(0,0),(1,0),(0,1)]
    for ((i,j),(h,l),y) in product(one,one,range(-2,9)):
        f += np.all(H @ (i,j,h,l,y) <= b, axis=1)
    return f

surv = sig[f1(sig)==3]
assert len(surv)==912
# Include the F(1)=9 control separately so the vertex enumeration is
# also tested on a polytope known to have a fractional vertex.
control = (1,2,0,-1,1)
test = np.vstack((surv,control))
b = rhs(test)
assert f1(test[-1:])[0] == 9
V = [set() for _ in test]
ht = H.tolist()
@cache
def det(rows,cols):
    if not rows:
        return 1
    return sum((-1)**j * ht[rows[0]][c] * det(rows[1:],cols[:j]+cols[j+1:])
               for j,c in enumerate(cols) if ht[rows[0]][c])

cols = tuple(range(5))
bases = 0
for rows in combinations(range(len(H)),5):
    D = det(rows,cols)
    if not D:
        continue
    bases += 1
    # Row-vector Cramer's rule: b_active @ cofactor_matrix / det.
    cof = np.array([[(-1)**(u+v)*det(rows[:u]+rows[u+1:],cols[:v]+cols[v+1:])
                     for v in cols] for u in cols], dtype=np.int64)
    num = b[:,rows] @ cof
    if D < 0:
        D, num = -D, -num
    ok = np.flatnonzero(np.all(num @ H.T <= D*b, axis=1))
    for ix in ok:
        vertex = tuple(map(int,num[ix]))
        g = gcd(D,*vertex)
        V[ix].add((D//g, *(x//g for x in vertex)))

def invariant(vertices):
    ds = tuple(sorted(Counter(v[0] for v in vertices).items()))
    if len(vertices)!=3 or ds!=((1,3),):
        return ds,None
    x,y,z = [v[1:] for v in vertices]
    u,v = [b-a for a,b in zip(x,y)], [b-a for a,b in zip(x,z)]
    index = gcd(*(u[i]*v[j]-u[j]*v[i] for i,j in combinations(cols,2)))
    return ds,index

hist = Counter(map(invariant,V[:-1]))
print("independent active bases",bases,"survivor vertex certificates",hist)
print("control vertices, histogram of reduced denominators",Counter(v[0] for v in V[-1]))
print("control fractional vertex (denominator,i_num,j_num,h_num,l_num,y_num)",
      next((v for v in sorted(V[-1]) if v[0]>1),None))
for key in hist:
    ix = next(i for i,vs in enumerate(V[:-1]) if invariant(vs)==key)
    print("class example signature",test[ix].tolist(),"vertices",sorted(V[ix]))
    if len(hist)>15:
        break
```
