```python
from itertools import combinations
from collections import Counter
import sympy as s

# Arbitrary simple rank-four matroids at h=3, not just F7*. With a=5
# and c<=2, let t count weight-2 lines and u count weight-3 planes
# containing none of them. Two weight-2 lines cannot be coplanar.
def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6
k,n=s.symbols('k n',integer=True)
# A pencil over a weight-2 line has n incident planes of weight 3,
# and all k-n others of weight 2. Every other line contributes zero.
print("h=3: exterior/inner weight-2 line contribution",
      s.expand((1-5+2*k+n)*C2(2)-2*(k-1)*C3(3)),
      "; ambient =",C3(4),"; net Q=4-2*t-u")

# If two uncharged planes meet, they share a weight-1 line: intersecting
# in at most a point violates the empty/point flag since 3+3>5.
# Their pencil with c=1 can accommodate exactly two increments of 2.
# Thus no three uncharged planes share a line. Four through one point
# need six distinct atoms of mass >=1 in its point flag, exceeding 5.
# If t=1, write K for the weight-2 line. It cannot be coplanar with any
# such pair-intersection line L: K and L would require a third plane of
# weight >=3 through L. A point in three uncharged planes is not in K.
# In its point flag, the plane p join K (mass >=2) meets no pair atom;
# other atoms belong to at most two of the three planes.
print("four-plane point obstruction:",C2(4),">",5)
print("t=1 triple-point capacity:",1*2+2*(5-2),"<",3*3)
print("t=1 empty-flag capacity for three planes:",1*2+2*(5-2),"<",3*3)
# For t=2 an uncharged plane would see two exterior weight-2 lines.
# Those must share a plane, impossible at h=3. For t=0, u<=5, since a
# point lies in at most three uncharged planes. Only u=5 could be negative.
print("largest u before testing bigness, by t:",{0:5,1:2,2:0})

# At t=0,u=5, all empty-flag mass is on triple points, and each of the
# five planes receives exactly 3. Index a triple point by the two planes
# missing it. The resulting graph weights total 5, degree 2 at every
# vertex. Enumerate all vertices of this fractional matching polytope.
V=tuple(range(5))
edges=list(combinations(V,2))
A=s.Matrix([[int(i in e) for e in edges] for i in V])
rhs=s.ones(5,1)*2
vertices=set()
for J in combinations(range(10),5):
    M=A[:,J]
    if M.det()==0: continue
    y=M.inv()*rhs
    if min(y)<0: continue
    x=[0]*10
    for j,z in zip(J,y): x[j]=z
    vertices.add(tuple(x))
profiles=Counter()
for x in vertices:
    es=[e for e,z in zip(edges,x) if z]
    matches=[(e,f) for e,f in combinations(es,2) if not set(e)&set(f)]
    assert matches
    profiles[tuple(sorted(z for z in x if z))]+=1
print("exact fractional degree-two vertices by positive weights:",dict(profiles))

# Such two edges in the support give two actual triple points on a
# common central plane T (the fifth vertex). On T take the conic class
# f: degree 2, multiplicity 1 on each of the four pair-intersection
# lines with the other top planes. The two triple points cover those
# four lines; no point lies on three of them. This proves all rank-three
# interval tests for f. Its pullback has height z_f(J)=z_f(J intersect T);
# zero-extension of the interval masses proves nefness on M itself.
h,d,degree=3,4,2
print("h=3 five-plane case: reduced degree",d,"four reduced marked weights", [2]*4,
      "fiber square",degree**2-4,"reduced pairing",degree*d-4*2)
assert degree*d-4*2==0

# Check the general gap-two fiber obstruction using exact polarization.
# For an inner line i: c=c_i, f=f_i, e=sum increments, e2=sum squares.
# All outer c=2 terms are included in 4(d*k-r.f); outer c=1 terms
# cost k-sum_visible f >=0 by the lifted fiber's [K,E] interval.
c,f,e,e2,N=s.symbols('c f e e2 N')
inner=-(N*c*c+2*c*e+e2)*f-(-N*f*c*c+2*(2-N*c-e)*c*f+2*N*c*c*f)
assert s.expand(inner+(4*c+e2)*f)==0
for ee in [(),(1,),(1,1),(2,)]:
    assert sum(i*i for i in ee)>=4*int(2 in ee)
print("D^2 pullback(f) <= 4*(d*k-r.f) = 0 in the only negative five-plane case.")

# At h=2, Q=1-(number of weight-2 lines). Two such lines are skew.
# At h=3, if some line has weight 3, center T on it. If there is no
# exterior weight-2 line the gap identity gives Q=0. Otherwise the two
# line weights add to a. In either saturation case a nef zero-cube
# upper bound is c1*F_L+c2*F_K, F_L the pullback of rank-two alpha.
x,y=s.symbols('x y')
print("cube of saturated upper bound modulo F_L^2=F_K^2=0:",
      s.reduced((x+y)**3,[x*x,y*y],x,y)[1])
```
