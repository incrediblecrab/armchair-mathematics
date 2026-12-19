```python
from collections import Counter
from itertools import combinations, product
from math import gcd
import sympy as S

t = S.symbols("t")
orders = (1, 2, 3, 4, 6, 12)
weights = [int(S.totient(q)) for q in orders]
P = lambda f: S.Poly(f, t, domain=S.ZZ)

# Realize the tight type Phi_2 Phi_3 Phi_12 with length-three
# carriers on both half-lines of the order-six fixed slice.
C = S.Matrix([[0,-1],[1,-1]])
D = S.Matrix([[1,-1],[1,0]])
v = [C**j*S.Matrix([1,0]) for j in range(3)]
pr = [S.Matrix([z,2*w[0],2*w[1]]) for z in (1,-1) for w in v]
pr += [S.Matrix([0,*(v[i]+v[(i+1)%3])]) for i in range(3)]
# Cone over the two triangular ends of [-1,1] x 2T. On each
# rectangular side cone its four boundary edges from its center.
fac = [(0,1,2),(3,4,5)]
for i in range(3):
    j = (i+1)%3
    rim = (i,j,j+3,i+3)
    fac += [(i+6,rim[k],rim[(k+1)%4]) for k in range(4)]
A3 = S.diag(-1,C)
assert all(S.Matrix.hstack(*(pr[j] for j in f)).det() != 0 for f in fac)
assert all(sum(set(e)<=set(f) for f in fac)==2
           for e in {tuple(sorted(e)) for f in fac for e in combinations(f,2)})

# Take the product with the two hexagon fans, exchanged with a twist.
Z,I = S.zeros(2),S.eye(2)
A = S.diag(A3,Z.row_join(I).col_join(D.row_join(Z)))
rays = [w.col_join(S.zeros(4,1)) for w in pr]
for offset in (3,5):
    for j in range(6):
        w = S.zeros(7,1)
        w[offset:offset+2,0] = D**j*S.Matrix([1,0])
        rays.append(w)
def subfaces(f):
    return [s for n in range(len(f)+1) for s in combinations(f,n)]
base = set(s for f in fac for s in subfaces(f))
def hexfaces(a):
    return {s for j in range(6) for s in subfaces((a+j,a+(j+1)%6))}
faces = {frozenset(a+b+c) for a,b,c in product(base,hexfaces(9),hexfaces(15))}
traces = []
for q in orders:
    H = A**(12//q)
    perm = [rays.index(H*w) for w in rays]
    assert {frozenset(perm[j] for j in F) for F in faces} == faces
    counts = Counter()
    for F in faces:
        if not all(perm[j] in F for j in F):
            continue
        left = set(F)
        ls = []
        while left:
            j = next(iter(left))
            n = 0
            while j in left:
                left.remove(j)
                j,n = perm[j],n+1
            ls.append(n)
        counts[tuple(sorted(ls))] += 1
    det = P(sum(c*t**j for j,c in enumerate(H.charpoly().all_coeffs())))
    ch = sum((n*P(t**sum(ls))*det.exquo(P(S.prod(1-t**j for j in ls)))
              for ls,n in counts.items()), P(0))
    assert ch.nth(4)==ch.nth(3)
    traces.append([int(ch.nth(i)) for i in (2,3,4)])
print("fan rays/facets",len(rays),sum(len(f)==7 for f in faces))
print("fan quadratic/cubic/quartic by order",traces)
def mult(row):
    a = sum(w*c for w,c in zip(weights,row))
    assert a%12==0
    return a//12
m2,m3,m4 = map(mult,zip(*traces))
print("invariant multiplicities",m2,m3,m4)
assert [r[1] for r in traces] == [165,65,3,5,-1,-1]

# A genuine proper-star lift, for b=0 and for a nonzero b.
# B is a parallelogram triangulated along a nonprimitive diagonal.
# Form B * Q, where Q is the lattice free sum of the above prism
# and two hexagons with its triangulation coned from 0_Q.
B = [S.Matrix(w) for w in ((0,0,1),(2,0,1),(0,1,1),(2,-1,1))]
bf = [(0,1,2),(0,1,3)]
for f in bf:
    mat = S.Matrix.hstack(*(B[i] for i in f))
    assert abs(mat.det())==2
    box = set()
    for halves in product(range(2),repeat=3):
        w = mat*S.Matrix(halves)/2
        if all(z.is_Integer for z in w):
            box.add(tuple(w))
    assert box == {(0,0,0),(1,0,1)}

# Both possible box supports (empty and diagonal) have full closed star
# in B. Restriction to the upper triangle kills the lower apex variable.
x = S.symbols("a b c u")
linear = list(S.Matrix.hstack(*B)*S.Matrix(x))
ideal = [x[2]*x[3],*linear]
gb = S.groebner(ideal,*x)
target = S.groebner([*ideal,x[3]],*x)
assert [gb.reduce(j)[1] for j in x]==[-x[3],-x[3],x[3],x[3]]
assert gb.reduce(x[3]**2)[1]==0 and all(target.reduce(j)[1]==0 for j in x)
print("B source ideal:",[p.as_expr() for p in gb.polys],
      "target ideal:",[p.as_expr() for p in target.polys])

# tau consists of the upper triangle and 0_Q. Its complete link is the
# 7-fan. Tensor the verified map Q[u]/u^2 -> Q with this fan ring.
for h in (0,1):
    print("box height",h,"global grade",3+h,
          "invariant (source, image, kernel)",(m3+m2,m3,m2))
```
