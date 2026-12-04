```python
from itertools import combinations, product
from math import gcd
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.optimize import linprog

print("Local catalog candidates:", sorted(str(p) for p in Path(".").glob("*")
      if any(s in p.name.lower() for s in ("finschi", "ringel", "chiro", "omlib", "catalog", "ic9"))))

# Reconstruct Ringel's uniform reorientation class offline. Use Pappus only
# to generate sign tables; accept a seed only with an exact nonrealizability certificate.
def cross(a, b):
    return tuple(a[(i+1)%3]*b[(i+2)%3] - a[(i+2)%3]*b[(i+1)%3] for i in range(3))

def primitive(p):
    d = gcd(*p)
    assert d and p[2]
    return tuple(x // (d if p[2] > 0 else -d) for x in p)

A = [(x,0,1) for x in (0,2,7)]
B = [(x,1,1) for x in (1,8,15)]
points = A + B + [primitive(cross(cross(A[i], B[j]), cross(A[j], B[i])))
                  for i,j in ((1,2),(2,0),(0,1))]
T = list(combinations(range(9), 3))
index = {t:i for i,t in enumerate(T)}
def sgn(x):
    return int(x > 0) - int(x < 0)

D = [sum(x*y for x,y in zip(points[i], cross(points[j],points[k]))) for i,j,k in T]
Z = [i for i,d in enumerate(D) if not d]
assert len(Z) == 9, (points, [T[i] for i in Z])
grad = []
for t in Z:
    i,j,k = T[t]
    row = [0]*27
    for v,w,u in ((i,j,k),(j,k,i),(k,i,j)):
        row[3*v:3*v+3] = cross(points[w], points[u])
    grad.append(row)
kernel = sp.Matrix(grad).T.nullspace()
assert len(kernel) == 1 and all(kernel[0])
first = tuple(1 if x > 0 else -1 for x in kernel[0])

def bracket(e,a,b):
    v = (e,a,b)
    return index[tuple(sorted(v))], (-1)**sum(v[i]>v[j] for i,j in combinations(range(3),2))

GP = []
for e in range(9):
    for a,b,c,d in combinations([v for v in range(9) if v != e],4):
        terms = []
        for u,v,w,x,sign in ((a,b,c,d,1),(a,c,b,d,-1),(a,d,b,c,1)):
            i,si = bracket(e,u,v)
            j,sj = bracket(e,w,x)
            terms.append((i,j,sign*si*sj))
        GP.append(terms)
assert len(GP) == 630

def certify(fill):
    ch = list(map(sgn,D))
    for i,x in zip(Z,fill):
        ch[i] = x
    rows, labels = [], []
    for terms in GP:
        signs = [s*ch[i]*ch[j] for i,j,s in terms]
        assert set(signs) == {-1,1}, "failed uniform chirotope axiom"
        h = signs.index(-sum(signs))
        i,j,_ = terms[h]
        for l,(k,m,_) in enumerate(terms):
            if l == h or not D[i]*D[j] or abs(D[i]*D[j]) != abs(D[k]*D[m]):
                continue
            # A realization would force |[i][j]| > |[k][m]| by this GP relation.
            row = [0]*len(T)
            for col,inc in ((i,1),(j,1),(k,-1),(m,-1)):
                row[col] += inc
            rows.append(row)
            labels.append((T[i],T[j],T[k],T[m]))
    mat = np.array(rows,dtype=int).T
    lp = linprog(np.zeros(len(rows)), A_eq=np.vstack((mat,np.ones(len(rows)))),
                 b_eq=[0]*len(T)+[1], bounds=(0,None), method="highs-ds")
    if lp.status == 2:
        return None
    assert lp.success, lp.message
    support = np.flatnonzero(lp.x > 1e-9)
    exact = sp.Matrix(mat[:,support].tolist())
    basis = exact.nullspace()
    assert len(basis) == 1
    v = basis[0] / basis[0][0]
    assert all(x>0 for x in v) and exact*v == sp.zeros(len(T),1)
    v = v * sp.ilcm(*(x.q for x in v))
    return ch, [(int(n),labels[i]) for n,i in zip(v,support)]

tested = set()
for fill in (first, tuple(-x for x in first), *product((-1,1), repeat=9)):
    if fill in tested:
        continue
    tested.add(fill)
    cert = certify(fill)
    if cert is not None:
        ch, inequalities = cert
        print("Seed: labels 0..8, g=0, sorted triples in itertools.combinations order")
        print("CHI =", "".join("+" if x==1 else "-" for x in ch))
        print("Uniform GP checks:", len(GP))
        print("Exact obstruction: each line is (multiplicity, larger bracket pair, smaller pair); absolute values.")
        for n,(a,b,c,d) in inequalities:
            print(n, a,b, ">", c,d)
        print("Product cancels identically, giving 1 > 1. Resolutions tried:",len(tested))
        break
else:
    print("No certified uniform seed recovered.")
```
