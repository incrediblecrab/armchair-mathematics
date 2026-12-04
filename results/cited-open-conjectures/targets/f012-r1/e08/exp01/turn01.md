```python
from itertools import product, combinations
from collections import Counter
from math import gcd
import sympy as S

# Base P = [-1,1] x (A free-sum B). A,B are triangles in separate Z^2's.
# The degree-b lattice condition is sum(z1,z2,w1,w2) == b mod 3.
tri = [(1,0), (0,1), (-1,-1)]
A = [v+(0,0) for v in tri]
B = [(0,0)+v for v in tri]
def pt(x,v): return (x,)+v
def rot(z): return (-z[1], z[0]-z[1])
def gen(p): return (-p[0],)+rot(p[1:3])+rot(p[3:5])
def facet(vs): return frozenset(vs)
def vol(F):
    p,*q = sorted(F)
    n = abs(S.Matrix([[a-b for a,b in zip(u,p)] for u in q]).det())
    assert n % 3 == 0
    return int(n)//3
def forms(z):
    x,y = z
    return (x+y, -2*x+y, x-2*y)

T = set()
for s in [-1,1]:
    V = [pt(x,v) for x in (0,s) for v in A+B]
    height = {p:int(not ((p[0]==0 and p[1:] in A) or
                         (p[0]==s and p[1:] in B))) for p in V}
    central = facet(p for p in V if height[p]==0)
    T.add(central)
    cells = [central]
    for Z,other,anchor in [(A,B,s),(B,A,0)]:
        for i in range(3):
            j = (i+1)%3
            a,b,c,d = pt(0,Z[i]),pt(0,Z[j]),pt(s,Z[i]),pt(s,Z[j])
            J = [pt(anchor,v) for v in other]
            cell = facet([a,b,c,d]+J)
            def lower(p):
                x = s*p[0]
                return forms(p[1:3])[i]+x-1 if Z==A else forms(p[3:5])[i]-x
            assert all(lower(p)<=height[p] for p in V)
            assert cell == facet(p for p in V if lower(p)==height[p])
            cells.append(cell)
            T.update([facet([a,b,d]+J), facet([a,c,d]+J)])
    # Distinct cells intersect in simplices, so the rectangle diagonals glue.
    for F,G in combinations(cells,2):
        vs = list(F&G)
        assert not vs or S.Matrix([[1,*v] for v in vs]).rank()==len(vs)

assert len(T)==26 and {facet(map(gen,F)) for F in T}==T
assert all(sum(p[1:])%3==1 for F in T for p in F)
def central_section(s):
    return {facet(p for p in F if p[0]==0) for F in T if any(p[0]==s for p in F)}
assert central_section(1)==central_section(-1)
hist = Counter(map(vol,T))
assert sum(v*n for v,n in hist.items())==30
print("Base maximal simplex volume histogram:", sorted(hist.items()))

# Compute the c-fixed cones from the maximal simplices, not from their traces.
# A fixed point only uses vertices in complete c-orbits of its carrier.
def cbase(p): return (p[0],)+rot(p[1:3])+rot(p[3:5])
slices = set()
for F in T:
    rays = set()
    for p in F:
        orb = {p,cbase(p),cbase(cbase(p))}
        if orb<=F:
            assert len(orb)==3 and all(sum(v[j] for v in orb)==0 for j in range(1,5))
            rays.add(p[0])
    slices.add(frozenset(rays))
maxfix = sorted(tuple(sorted(f)) for f in slices if not any(f<h for h in slices))
assert maxfix==[(-1,0),(0,1)]

# Join the base with the free sum R_k of 2k lattice hexagons.
# Its invariant triangulation takes 0 and one consecutive rim edge per plane.
# Its c-fixed slice is just the lattice origin. In the join's fixed lattice
# coordinates (x,b/3,r), total degree is b+r. Each maximal cone has three rays.
for I in maxfix:
    rays = [S.Matrix([3*x,1,0]) for x in I]+[S.Matrix([0,0,1])]
    hs = [3*v[1]+v[2] for v in rays]
    assert all(gcd(*map(int,v))==1 for v in rays) and hs==[3,3,1]
    cubic = S.Matrix.hstack(*(v*(3//int(h)) for v,h in zip(rays,hs)))
    # U = 2 trivial + sign; W = 2 trivial + k copies of the faithful real plane.
    # Only the last ray supplies a degree-one monomial, and it is K-trivial.
    mixed = cubic.copy()
    mixed[0,:] = S.zeros(1,3)
    print("Fixed cone", I, "heights", list(map(int,hs)), "cubic |det|",
          abs(cubic.det()), "mixed rank", mixed.rank(), "/", cubic.rank())

t = S.symbols("t")
orders = (1,2,3,4,6,12)
wt = (1,1,2,2,2,4)
C = S.Matrix([[0,-1],[1,-1]])
D = S.diag(S.Matrix([[-1]]), C, C, S.ones(1))
R = S.Matrix([[1,-1],[1,0]])
J = S.zeros(2).row_join(S.eye(2)).col_join(R.row_join(S.zeros(2)))
assert J**12==S.eye(4) and all((J**p-S.eye(4)).det()!=0 for p in (1,2,3,4,6))
def detpoly(X):
    return S.Poly.from_list(list(reversed(X.charpoly().all_coeffs())),t).as_expr()

# Definition 2.10 on the base, using directly enumerated fixed lattice counts.
bd = 7
shell = Counter(max(forms((x,y))) for x,y in product(range(-bd,bd+1),repeat=2))
assert all(shell[n]==(3*n if n else 1) for n in range(bd+1))
base, extra = {}, {}
for o in orders:
    p = 12//o
    L = []
    for m in range(bd+1):
        nq = (sum(shell[a]*shell[b] for a in range(m+1) for b in range(m-a+1)
                  if (m-a-b)%3==0) if p%3==0 else int(m%3==0))
        L.append(nq*(2*m+1 if p%2==0 else 1))
    v = S.Poly(detpoly(D**p)*sum(n*t**i for i,n in enumerate(L)),t)
    base[o] = sum(v.nth(i)*t**i for i in range(bd+1))
    assert S.degree(base[o],t)<=5
    # The hexagon gauge is max(|x|,|y|,|x-y|); its positive shells have 6m points.
    # Gauges add in the free sum, so its identity numerator multiplies over planes.
    extra[o] = (1+4*t+t*t)**2 if o==1 else detpoly(J**p)
print("Base trace polynomials:", [base[o] for o in orders])
print("Moving-pair trace factors:", [S.factor(extra[o]) for o in orders])

def coeffs(f):
    return list(map(int,reversed(S.Poly(f,t).all_coeffs())))
def mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    return v

H = {o:coeffs(base[o]) for o in orders}
factors = {o:coeffs(extra[o]) for o in orders}
first = None
qhits = []
trend = []
for k in range(1,21):
    H = {o:mul(H[o],factors[o]) for o in orders}
    for m in range(len(H[1])):
        h = tuple(H[o][m] if m<len(H[o]) else 0 for o in orders)
        block = h[2]+h[4]+2*h[5]
        total = sum(a*b for a,b in zip(h,wt))
        assert total%12==0 and total>=0
        if m==3:
            trend.append((k,block))
        if block<0 and first is None:
            first = (k,m,h,block,total,total//12)
        if h[0]>0 and total==0:
            qhits.append((k,m,h))
    if k==4:
        h = tuple(H[o][3] for o in orders)
        print("k=4 degree=3 traces:",h,"weighted sum:",sum(a*b for a,b in zip(h,wt)))
print("First negative (k,m,traces,block,full sum,multiplicity):",first)
print("Degree-three coset sums:",trend)
print("Question 4.36 hits in all supported degrees for k=1..20:",qhits)
```
