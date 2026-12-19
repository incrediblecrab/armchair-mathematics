```python
from itertools import product, combinations, accumulate
from collections import Counter
from functools import cache
import numpy as np
from sympy import Matrix

# h(i,0), h(5-j,j), h(0,j) have successive increments lambda, mu, nu.
n = 5
P = [(i,j) for j in range(6) for i in range(6-j)]
X = [(i,j) for i,j in P if i and j and i+j < n]
R = []
for a,b in [((1,0),(0,1)), ((0,1),(-1,1)), ((-1,1),(-1,0))]:
    for i,j in P:
        p = (i,j)
        q = (i+a[0],j+a[1])
        s = (i+b[0],j+b[1])
        t = (q[0]+b[0],q[1]+b[1])
        if q in P and s in P and t in P:
            R.append({q:1, s:1, p:-1, t:-1})
A = tuple(tuple(row.get(x,0) for x in X) for row in R)
assert len(R) == 30 and len(X) == 6
AN = np.array(A, dtype=np.int64)

def offsets(l,m,v):
    H = {(i,0):s for i,s in enumerate(accumulate(l, initial=0))}
    H.update({(0,j):s for j,s in enumerate(accumulate(v, initial=0))})
    H.update({(5-j,j):sum(l)+s for j,s in enumerate(accumulate(m, initial=0))})
    return tuple(sum(c*H.get(p,0) for p,c in row.items()) for row in R)

# Assign the six coordinates in row order. Each rhombus gives an exact
# integer lower or upper bound when its last unknown is reached.
src = ["def hives(b):", "    out = []"]
for j in range(6):
    lo, hi = [], []
    for k,row in enumerate(A):
        if not row[j] or any(row[j+1:]):
            continue
        rest = f"b[{k}]" + "".join(
            ("+" if row[i]>0 else "-") + f"x{i}" for i in range(j) if row[i])
        if row[j] == 1:
            lo.append(f"-({rest})")
        else:
            hi.append(f"({rest})")
    assert lo and hi
    L = lo[0] if len(lo)==1 else "max("+",".join(lo)+")"
    U = hi[0] if len(hi)==1 else "min("+",".join(hi)+")"
    src.append("    "*(j+1) + f"for x{j} in range({L}, {U}+1):")
assert all(any(row) for row in A)
src += ["    "*7 + "out.append((x0,x1,x2,x3,x4,x5))", "    return out"]
exec("\n".join(src))

@cache
def piv(rows):
    return tuple(Matrix([A[i] for i in rows]).rref()[1]) if rows else ()

@cache
def minor(rows, cols):
    if not rows:
        return 1
    return sum((-1)**k * A[rows[0]][c] *
               minor(rows[1:], cols[:k]+cols[k+1:])
               for k,c in enumerate(cols) if A[rows[0]][c])

@cache
def hull(active):
    # At the barycenter of the enumerated hives the tangent cone is
    # A_active u >= 0. Quotient its lineality by using pivot columns:
    # this preserves its entire slack image. The resulting pointed cone
    # has every extreme ray cut out by r-1 independent active normals.
    J = piv(active)
    r = len(J)
    if not r:
        return 6, active
    rays = set()
    for I in combinations(active,r-1):
        ray = tuple((-1)**k * minor(I,J[:k]+J[k+1:]) for k in range(r))
        if any(ray):
            rays.add(ray)
    assert rays
    Q = AN[np.ix_(active,J)]
    V = np.array(sorted(rays), dtype=np.int64).T
    S = Q @ V
    pos = (S >= 0).all(axis=0)
    neg = (S <= 0).all(axis=0)
    opens = (S[:,pos] > 0).any(axis=1) | (S[:,neg] < 0).any(axis=1)
    fixed = tuple(i for i,op in zip(active,opens) if not op)
    return 6-len(piv(fixed)), fixed

def geometry(h,b):
    S = np.array(h,dtype=np.int64) @ AN.T + b
    assert (S >= 0).all()
    active = tuple(int(i) for i in np.flatnonzero(S.max(axis=0)==0))
    d,F = hull(active)
    movable = [i for i in range(30) if i not in F]
    interior = int((S[:,movable] > 0).all(axis=1).sum())
    return d,interior,F

shapes = sorted(tuple(sum(g[i:]) for i in range(5))
                for g in product(range(3),repeat=4) if g.count(0)==1)
assert len(shapes)==32
valid = 0
base = Counter()
results = Counter()
examples = {}
failure = None
near = None
for l,m,w in product(shapes, repeat=3):
    q,rem = divmod(sum(l)+sum(m)-sum(w),5)
    if rem or q<0:
        continue
    valid += 1
    v = tuple(x+q for x in w)
    b = offsets(l,m,v)
    h = hives(b)
    base[len(h)] += 1
    if len(h) != 3 and not (len(h)==4 and near is None):
        continue
    d,interior,F = geometry(h,b)
    if len(h)==4:
        if d==3:
            near = (l,m,v,h,[len(hives(tuple(M*x for x in b))) for M in (2,3)])
        continue
    h2 = hives(tuple(2*x for x in b))
    key = (d,interior,len(h2))
    results[key] += 1
    examples.setdefault(key,(l,m,v,h,h2,F))
    if d==2:
        assert len(h2)==6+interior
    for M in ((2,3,4) if d>=3 else (2,)):
        hm = h2 if M==2 else hives(tuple(M*x for x in b))
        if len(hm) not in (2*M+1,(M+1)*(M+2)//2) and failure is None:
            failure = (l,m,v,M,d,h,hm)

print("interior coordinate order:",X)
print("ordered gap triples:",32**3,"size-admissible:",valid,
      "positive:",valid-base[0],"base count three:",base[3])
print("(rational dimension, relative-interior integer count, L(2)): ordered frequency",
      sorted(results.items()))
for key,example in sorted(examples.items()):
    print("example",key,"(lambda,mu,nu,hives at 1,hives at 2,globally tight rhombus indices):",example)
print("dimension-three control with four integer hives (lambda,mu,nu,hives at 1,[L(2),L(3)]):",near)
print("counterexample (lambda,mu,nu,M,dimension,hives at 1,hives at M):",failure)
```
