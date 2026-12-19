```python
from itertools import product, combinations
from fractions import Fraction as F
from collections import Counter
import sympy as sp

# Can a finite tree with rational, axis-aligned quaternion splits certify
# the boundary-only equality point from turn 5? Work in an explicit KZ chart.
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
def l1(a): return sum(map(abs,a))
def enum_pair(B):
    C=tuple(cross(B[i-2],B[i-1]) for i in range(3))
    D=dot(B[0],C[0])
    assert D>0 and all(dot(B[i],C[j])==D*(i==j) for i in range(3) for j in range(3))
    def enum(M,N):
        U=min(map(l1,M))
        bounds=tuple(U*max(map(abs,v))//D for v in N)
        T=[]
        for n in product(*(range(-k,k+1) for k in bounds)):
            if not any(n): continue
            v=tuple(dot(n,row) for row in zip(*M))
            if l1(v)<=U: T.append((l1(v),v))
        p=min(t[0] for t in T)
        return p,sorted(v for h,v in T if h==p),bounds
    return D,enum(B,C),enum(C,B)

B=((4,4,4),(2,-3,7),(4,-6,-2))
D,(P,A,bp),(Q,C,bq)=enum_pair(B)
assert (D,P,Q)==(320,12,80)
# The primitive body diagonal has squared Euclidean norm P^2/3, and is
# the unique shortest Euclidean direction by equality in Cauchy-Schwarz.
assert [v for v in A if 3*dot(v,v)==P*P]==[(-4,-4,-4),(4,4,4)]
# (u,j)=(y-x,z-x) spans an index-80 planar lattice u=15j mod 80:
# the two remaining columns give (-5,5),(-10,-6), determinant 80.
assert all((y-x-15*(z-x))%80==0 for x,y,z in B)
assert (-5)*(-6)-5*(-10)==80
# Squared Euclidean projected length = (2/3)(u^2-uj+j^2).
# The quadratic form is >= 3/4 times max(u^2,j^2).
short=[(u,j) for u,j in product(range(-10,11),repeat=2)
       if (u or j) and (u-15*j)%80==0 and u*u-u*j+j*j<=75]
assert short==[(-5,5),(5,-5)]

M=sp.Matrix.hstack(*(sp.Matrix(v) for v in B))
S=sp.Matrix([[0,1,0],[0,0,1],[1,0,0]])
sq=sp.sqrt
X=(sq(2)-1)*(sq(3)-sq(2))
Y=sq(2)-sq(3)
Z=sq(2)-1
v=sp.Matrix([X,Y,Z])
def simp(e): return sp.radsimp(sp.expand(e)).expand()
def skew(v):
    x,y,z=v
    return sp.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])
R=((1-v.dot(v))*sp.eye(3)+2*v*v.T+2*skew(v))/(1+v.dot(v))
R=R.applyfunc(simp)
T=(R.T*S*M/sq(48)).applyfunc(simp)
r=5*sq(6)/12; s=2*sq(2)/3
assert (T-sp.Matrix([[1,sp.Rational(1,2),-sp.Rational(1,3)],
                     [0,r,2*r/5],[0,0,s]])).applyfunc(simp)==sp.zeros(3)
print("KZ B columns:",B,"inverse bounds:",bp,bq,"minima:",P,Q,"product:",F(P*Q,D))
print("Normalized KZ shape (a,b,c,r,s):", (F(1,2),-F(1,3),F(2,5),r,s),
      "nearest-chart coordinates:",[simp(t) for t in v])
# Q(sqrt(2),sqrt(3)) has basis 1,sqrt(2),sqrt(3),sqrt(6).
def field(e):
    e=simp(e)
    a=[e.coeff(k) for k in (sq(2),sq(3),sq(6))]
    c=simp(e-sum(t*k for t,k in zip(a,(sq(2),sq(3),sq(6)))))
    assert all(t.is_Rational for t in [c]+a)
    return (c,*a)
assert all(any(field(t)[1:]) for t in v)
assert all(sp.sign(simp(t))==1 for t in (X,-Y,Z-X,Z+Y,1-X+Y-Z))
# Only the z=sqrt(2)-1 nearest-rotation face is tight. Both x and y can
# vary in both directions on that face. These conditions suffice for
# identity to be nearest: compare against all 24 unit quaternion lifts.
for h in product((-1,0,1),repeat=4):
    H=dot(h,h)
    if H in (1,2,4):
        assert sp.sign(simp(H-dot(h,(1,X,Y,Z))**2)) in (0,1)
print("All three chart coordinates irrational; closed chart admits a two-sided (x,y) patch at fixed z.")

# In any certifying hull at equality the two convex combinations must be
# body diagonals. The dual combination in SCALED coordinates must be
# Q*sigma/3. Even a zero-weight dual label cannot be longer: it pairs
# to D with the primal combination P*sigma/3 and is in sigma's orthant.
# Test the necessary dual convex-hull condition without the zero contact.
def det2(a,b): return a[0]*b[1]-a[1]*b[0]
def contains_center(ws,sigma):
    pts=[tuple(3*sigma[j]*w[j]-Q for j in range(2)) for w in ws]
    if (0,0) in pts: return True
    if any(det2(a,b)==0 and dot(a,b)<0 for a,b in combinations(pts,2)): return True
    for a,b,c in combinations(pts,3):
        q=det2(a,b),det2(b,c),det2(c,a)
        if min(q)>0 or max(q)<0: return True
    return False
zero=(48,32,0)
assert set(v for v in C if 0 in v)=={zero,tuple(-a for a in zero)}
for h,k in product((-1,1),repeat=2):
    sig=(1,h,k)
    good=[w for w in C if all(a*b>=0 for a,b in zip(w,sig))]
    print("dual orthant",sig,"center possible with / without zero contact:",
          contains_center(good,sig),contains_center([w for w in good if 0 not in w],sig))
    assert not contains_center([w for w in good if 0 not in w],sig)

# For q=(1,v), the physical infinitesimal rotation for dv is proportional
# to omega=dv+v cross dv. These are angular velocities in the permuted
# coordinate frame. The omitted scalar 2/(1+v.v) is strictly positive.
omegas=((1,Z,-Y),(-Z,1,X))
def perm(w): return (w[1],w[2],w[0])
def tangent(g): return [field(dot(perm(g),o)) for o in omegas]
# The zero coordinate in the original frame crosses sign on the chart face.
assert any(any(w) for w in tangent(cross(zero,(0,0,1))))
print("Zero-contact sign crosses the seam patch; no fixed hull witnesses work throughout it.")

# A direct leaf valid at the center MUST use shortest vectors on both
# sides. Each pair is tested against exact first derivatives on the seam.
# At a zero coordinate, every incident sign vector gives a linear support
# to the norm, so ONE nonconstant support suffices to rule out the leaf.
def signs(w):
    return product(*[(1,) if t>0 else (-1,) if t<0 else (-1,1) for t in w])
seen=0; stationary=[]
for a,c in product([a for a in A if a>(0,0,0)],[c for c in C if c>(0,0,0)]):
    nonconstant=False
    for p,m in product(signs(a),signs(c)):
        g=tuple(Q*u+P*t for u,t in zip(cross(a,p),cross(c,m)))
        if any(any(w) for w in tangent(g)):
            nonconstant=True
            break
    seen+=1
    if not nonconstant: stationary.append((a,c))
print("Direct pairs up to independent signs:",seen,"with no increasing first-order seam direction:",stationary)
assert not stationary

# Search the obstruction on both sides using EXACT rational rotations,
# not rounded substitutes for KZ parameters. Rotation about the second
# Gram-Schmidt axis preserves R=Rz(pi/4)Ry(theta), hence stays on the seam.
axis=(0,-1,1)
for k in (32,128,512,2048):
    vals=[]
    for e in (-1,1):
        def rotate(w):
            h=cross(axis,w); b=dot(axis,w)
            return tuple((k*k-2)*x+2*t*b+2*k*e*y for x,t,y in zip(w,axis,h))
        Br=tuple(rotate(w) for w in B)
        Dr,(p,_,limp),(q,_,limq)=enum_pair(Br)
        val=F(p*q,Dr)
        if val>3:
            print("COUNTEREXAMPLE:",Br,Dr,p,q,limp,limq,flush=True)
        vals.append((1 if rotate(zero)[2]>0 else -1,val))
    print("signed dual z, exact product at quaternion parameter +/-1/"+str(k),vals)

print("A finite rational axis-aligned forest with these three fixed-witness leaf types cannot close this root: "
      "its box containing the irrational orientation contains the two-sided seam patch. "
      "This obstructs that replay format, not the conjecture. The natural non-axis cut is the sign of (B^-T m)_z.")
```
