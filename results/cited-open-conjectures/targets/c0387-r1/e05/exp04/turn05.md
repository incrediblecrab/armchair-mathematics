```python
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
from math import gcd, comb
from fractions import Fraction
from functools import lru_cache
import sympy as sp

t = sp.symbols("t")
types = [(m,s) for m in range(1,8) for s in range(1+int(m in (3,6,7)))]
def lab(T): return str(T[0])+("s" if T[1] else "")
R = [(1,0),(1,-1),(0,-1),(-1,0),(-1,1),(0,1)]
Y = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
I = [3,5,1]
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def det(x,y): return x[0]*y[1]-x[1]*y[0]
outer = [add(Y[i],Y[(i+1)%6]) for i in I]
pins = [(0,0)]+Y+outer
assert set(pins)=={(a,b) for a in range(-2,2) for b in range(-1,a+2)}
hexagon = [(c,f) for c,f in product(range(-1,2),repeat=2) if abs(c-f)<=1]
def fiber(T,y):
    (m,s),(a,b)=T,y
    return [(c,f) for c,f in hexagon if (not m&1 or b-c<=1)
            and (not m&2 or (f if s else c)-a<=1)
            and (not m&4 or max(c-b,a-c)<=1)]

def vertices(D):
    W=[]
    for i,y in enumerate(Y):
        z=Y[(i+1)%6]
        assert det(y,z)==1
        w=(D[y]*z[1]-D[z]*y[1], y[0]*D[z]-z[0]*D[y])
        assert all(dot(w,v)<=D[v] for v in Y)
        W.append(w)
    return W
def twice_area(P): return sum(det(v,P[i-1])*-1 for i,v in enumerate(P))
def boundary(P):
    return sum(gcd(a-x,b-y) for (a,b),(x,y) in zip(P,P[1:]+P[:1]))
def psum(P,Q): return [add(x,y) for x,y in zip(P,Q)]
def mixed(P,Q):
    twice=twice_area(psum(P,Q))-twice_area(P)-twice_area(Q)
    assert twice>=0 and twice%2==0
    return twice//2
H=vertices(dict.fromkeys(Y,1))
assert twice_area(H)==boundary(H)==6

# The one-block central corrections follow from Pick's formula, by summing
# over the six unimodular local sectors. Coefficients of u and u^2 are
# respectively sum(area+boundary/2) and sum(adjacent mixed areas).
@lru_cache(None)
def corner_slope(cost):
    v=[t**b/(1-t**b) for b in cost]
    num=sp.Poly(sp.cancel((1-t)**2*(1+sum(v)+sum(z*v[i-1] for i,z in enumerate(v)))),t)
    slope=int(num.nth(1))-2
    assert num.as_expr()==sp.expand((1+t)**2+slope*t)
    return slope

Psum,A,F,B={},{},{},{}
for T in types:
    D=[{} for _ in R]
    for y in pins:
        S=fiber(T,y)
        supports=[max(dot(v,z) for z in S) for v in R]
        for j,v in enumerate(R):
            assert abs(det(v,R[j-1]))==1
            assert any(dot(v,z)==supports[j] and dot(R[j-1],z)==supports[j-1] for z in S)
            D[j][y]=1-supports[j]
    P=[vertices(row) for row in D]
    assert all(mixed(H,p)==boundary(p) for p in P)
    A[T]=sum(Fraction(twice_area(p)+boundary(p),2) for p in P)
    F[T]=sum(mixed(p,P[j-1]) for j,p in enumerate(P))
    Psum[T]=[tuple(map(sum,zip(*ws))) for ws in zip(*P)]
    costs=[tuple(1+row[v]-row[Y[i]]-row[Y[(i+1)%6]] for row in D)
           for i,v in zip(I,outer)]
    assert min(min(b) for b in costs)>=1
    B[T]=tuple(corner_slope(b) for b in costs)
    m,s=T
    assert A[T]==bool(m&1)+bool(m&2)+2*bool(m&4)
    assert F[T]==int(s and (m&4)!=0)
    assert B[T]==(2 if not m&2 else int(F[T]),2,0 if m&1 else 2)
    print("type",lab(T),"a,f",int(A[T]),F[T],"corner slopes",B[T],
          "corner ray costs",[''.join(map(str,b)) for b in costs])
C={(x,y):mixed(Psum[x],Psum[y]) for x,y in combinations_with_replacement(types,2)}
print("pair coefficient histogram",dict(sorted(Counter(C.values()).items())),
      "C44",C[(4,0),(4,0)])

# For fixed c=c_1, no new pair decomposition of the four obstruction
# vertices can first appear after the second block: the two arcs have
# at most one spare internal vertex if they compose into a path, and
# disjoint arcs have their four endpoints determined by their sum.
for n in (1,2,4,10):
    arcs={(0,1),(1,2),(2,0)}
    for j in range(n):
        c,f=3+2*j,4+2*j
        arcs.update(permutations((0,c,f),2))
        arcs.update(((2,c),(c,1)))
    e=[0]+[16**j for j in range(2*n+2)]
    def val(arc):
        a,b=arc
        return e[b]-e[a]
    V=[0]+[val(v) for v in sorted(arcs)]
    counts=Counter(x+y for x,y in combinations_with_replacement(V,2))
    w=list(map(val,[(0,1),(1,2),(2,3),(0,3)]))
    assert w[0]+w[1]+w[2]==w[3]
    assert all(counts[w[i]+w[j]]==1 for i in range(4) for j in range(i))
    print("all-4 clique",n,"blocks; six unique pairs; half-sum equals fourth arc")

# Closed-form check directly against the complete n=2 Ehrhart numerator,
# without using palindromicity to fill any coefficient.
n=2; d=6
e=[0]+[16**j for j in range(d)]
arcs={(0,1),(1,2),(2,0)}
for c,f in [(3,4),(5,6)]:
    arcs.update(permutations((0,c,f),2))
    arcs.update(((2,c),(c,1)))
V={0}|{e[b]-e[a] for a,b in arcs}
S={0}; L=[1]
for k in range(1,d+2):
    S={x+y for y in V for x in S}; L.append(len(S))
h=[sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1)) for i in range(d+2)]
print("n=2 all-4 full direct counts",L,"numerator through degree d+1",h)
```
