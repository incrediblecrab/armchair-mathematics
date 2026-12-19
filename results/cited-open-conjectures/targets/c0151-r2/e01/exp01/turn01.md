```python
import itertools, math
from fractions import Fraction as F
import numpy as np
import sympy as sp

a,b,c,d,x = sp.symbols("a b c d x")
E = sp.Matrix([[0,2*b,2*c,0],[a,b,c,d],[a,b,0,2*d],[0,b,2*c,d]])
O = sp.Matrix([[-b,c,d],[b,0,0],[b,0,-d]])
P = [M.charpoly(x).as_poly() for M in (E,O)]
coeff = [sp.lambdify((a,b,c,d), p.all_coeffs(), "math") for p in P]
print("Characteristic polynomials:", [p.as_expr() for p in P])
# Each block is similar to a positive diagonal congruence of its
# symmetric unit-weight block; hence its inertia is independent of weights.
print("Unit-weight root isolations:", [p.as_expr().subs({a:1,b:1,c:1,d:1}) for p in P])
D = 10**6
def sign_at(co, k):
    acc, scale = co[0], 1
    for v in co[1:]:
        scale *= D
        acc = acc*k + v*scale
    return (acc>0)-(acc<0)

def isolate(co, guesses, expected):
    boxes = []
    for g in guesses:
        k = math.floor(float(g)*D)
        l,u = max(0,k-1),k+2
        if sign_at(co,l)*sign_at(co,u) > 0:
            break
        boxes.append((F(l,D),F(u,D),1))
    if (len(boxes)==expected and all(l>0 for l,u,m in boxes)
            and all(i[1]<j[0] for i,j in zip(boxes,boxes[1:]))):
        return boxes
    return [(F(l),F(u),m) for ((l,u),m) in
            sp.Poly.from_list(co,x).intervals(eps=sp.Rational(1,D)) if l>0]

def batch(rows):
    if not rows:
        return
    W = np.array(rows,dtype=float)
    a,b,c,d = W.T
    z = np.zeros_like(a)
    def sym(rows):
        return np.array(rows).transpose(2,0,1)
    ab,ac,bc,bd,cd = (np.sqrt(v) for v in (2*a*b,2*a*c,b*c,b*d,c*d))
    e = np.linalg.eigvalsh(sym([[z,ab,ac,z],[ab,b,bc,bd],
                                [ac,bc,z,2*cd],[z,bd,2*cd,d]]))[:,-2:]
    o = np.linalg.eigvalsh(sym([[-b,bc,bd],[bc,z,z],[bd,z,-d]]))[:,-1:]
    for w,re,ro in zip(rows,e,o):
        n = w[0]+2*sum(w[1:])
        boxes = [isolate(f(*w),r,k) for f,r,k in zip(coeff,(re,ro),(2,1))]
        assert [sum(t[2] for t in s) for s in boxes]==[2,1]
        lower,upper = [sum(m*t[i]**2 for s in boxes for t in s for m in [t[2]])
                       for i in (0,1)]
        yield w,n,boxes,9*lower/(4*n*n),9*upper/(4*n*n)

grid = range(1,25)
total = skipped = checked = 0
rows = []
for w in itertools.product(grid,repeat=4):
    if math.gcd(*w)!=1:
        continue
    total += 1
    A,B,C,Dd = w
    n = A+2*(B+C+Dd)
    two_m = 4*A*(B+C)+2*(B*B+Dd*Dd)+4*B*(C+Dd)+8*C*Dd
    if 27*two_m <= 16*n*n:
        skipped += 1
    else:
        rows.append(w)
best = None
unresolved = []
for start in range(0,len(rows),2048):
    for w,n,boxes,lo,hi in batch(rows[start:start+2048]):
        checked += 1
        if best is None or lo>best[0]:
            best = (lo,hi,w,n,boxes)
        if hi>=1:
            unresolved.append((w,lo,hi,boxes))
print("Primitive tuples in [1,24]^4; edge-filtered; root-certified:",total,skipped,checked)
print("Largest certified lower ratio 9s+/(4n²) among filter survivors:",best)
print("Not certified strictly below 1:",len(unresolved),unresolved[:5])
```
