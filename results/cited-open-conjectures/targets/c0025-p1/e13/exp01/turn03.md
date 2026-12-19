```python
from collections import Counter, deque
from fractions import Fraction
from itertools import permutations, product
from math import gcd
import numpy as np
from sympy import Matrix

# Resolve mixed classes lying over the *covered* nonregular semisimple
# classes. Compute the rational centralizer root data for the actual fold.
I = np.eye(6, dtype=np.int16)
A = 2*I
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    A[i,j] = A[j,i] = -1
gamma = I[[4,3,2,1,0,5]]
B = np.array([[1,0,0,0],[0,1,0,0],[0,0,1,0],
              [0,1,0,0],[1,0,0,0],[0,0,0,1]], dtype=np.int16)
def reflection(r):
    return I - np.outer(r, r @ A)
gens = [reflection(r) for r in I]
def closure(gs):
    seen = {I.tobytes(): I}
    todo = [I]
    while todo:
        w = todo.pop()
        for v in gs:
            m = v @ w
            k = m.tobytes()
            if k not in seen:
                seen[k] = m
                todo.append(m)
    return list(seen.values())
folded = closure([gens[0]@gens[4], gens[1]@gens[3], gens[2], gens[5]])
assert len(folded) == 1152

roots = set(map(tuple,I.tolist()))
todo = list(roots)
while todo:
    x = todo.pop()
    for v in gens:
        y = tuple(map(int,v @ x))
        if y not in roots:
            roots.add(y)
            todo.append(y)
positive = sorted(r for r in roots if sum(r)>0)
z = np.array(next(x for x in product(range(3),repeat=6)
                  if any(x) and not any((A@x)%3)), dtype=np.int16)
def central_shifts(d,x):
    m = 3*d
    x0 = tuple(map(int,(3*x)%m))
    seen,todo = {x0}, [x0]
    while todo:
        t = todo.pop()
        for v in gens:
            u = tuple(map(int,(v@t)%m))
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return sum(tuple(map(int,(3*x+j*d*z)%m)) in seen for j in range(3))

def det2(w):
    return abs(int(Matrix((2*w-np.eye(len(w),dtype=np.int16)).tolist()).det()))

# Each covered label below is represented by its coroot coordinates x/d.
# The supplied centralizer orders from turn 2 serve only as checks.
labels = [
 (3,(1,2,3,2,1,2),27590492160), (3,(2,3,4,3,2,2),1567641600),
 (3,(2,4,6,4,2,3),10077696), (5,(3,5,7,5,3,4),100800),
 (7,(3,6,9,6,3,5),141120), (7,(5,9,12,9,5,6),1176),
 (9,(5,9,13,9,5,7),324), (9,(6,11,15,11,6,8),162),
 (15,(7,14,20,14,7,11),900), (15,(9,17,25,18,10,13),90)]
for d,coords,expected in labels:
    x = np.array(coords,dtype=np.int16)
    pos = [r for r in positive if (r @ (A@x))%d==0]
    decomposable = {tuple(a+b for a,b in zip(u,v)) for u in pos for v in pos}
    simple = [r for r in pos if r not in decomposable]
    R = np.array(pos,dtype=np.int16).T
    # Pick a representative on the torus for which Frobenius also preserves
    # the chosen positive roots of the semisimple centralizer.
    w = next(v for v in folded if not np.any((2*v@x-x)%d)
             and np.all(np.sum(v@R,axis=0)>0))
    f = w @ gamma
    wc = closure([reflection(np.array(r,dtype=np.int16)) for r in simple])
    hpos = np.array([r for r in pos if r <= tuple(gamma@r)],dtype=np.int16).T
    pg = ph = 0
    for v in wc:
        if np.array_equal(v@f,f@v):
            pg += 2**int(np.count_nonzero(np.sum(v@R,axis=0)<0))
            if np.array_equal(v@gamma,gamma@v):
                ph += 2**int(np.count_nonzero(np.sum(v@hpos,axis=0)<0))
    cg = Fraction(det2(f)*pg*central_shifts(d,x),3)
    ch = det2((w@B)[[0,1,2,5],:])*ph
    assert cg == expected and int(cg)%ch==0
    def node_perm(mat):
        return tuple(simple.index(tuple(mat@r))+1 for r in simple)
    edges = [(i+1,j+1) for i,r in enumerate(simple) for j,t in enumerate(simple[:i])
             if np.array(r)@A@t != 0]
    print(f"|s|={d} C_G={cg} C_H={ch} nodes={len(simple)} edges={edges}"
          f" F={node_perm(f)} graph={node_perm(gamma)}")

# In the order-9, C_G=324 row the root group is A1 x A1,
# Frobenius fixes both nodes and the graph involution swaps them.
# Compute the actual unipotent fusion in S3 x S3 from diagonal S3.
S = list(permutations(range(3)))
e = tuple(range(3))
def mul(g,h): return tuple(g[i] for i in h)
def inv(g): return tuple(g.index(i) for i in e)
def conj(g,h): return mul(mul(h,g),inv(h))
invol = [g for g in S if mul(g,g)==e]
unip = set(product(invol,repeat=2))
diagonal = {(u,u) for u in invol}
rows = []
while unip:
    a,b = min(unip)
    cl = {(conj(a,g),conj(b,h)) for g,h in product(S,repeat=2)}
    unip -= cl
    rows.append((9 if (a,b)==(e,e) else 18,324//len(cl),bool(cl&diagonal)))
print("Above order-9 label with centralizer 324: (order,centralizer,meets H)",
      sorted(rows))
extra = sum(Fraction(1,c) for _,c,hit in rows if not hit)
print("Additional missing mass at this covered semisimple label:",extra)
print("Certified subtotal including all eight missing semisimple labels:",
      Fraction(2518,7315)+extra)
```
