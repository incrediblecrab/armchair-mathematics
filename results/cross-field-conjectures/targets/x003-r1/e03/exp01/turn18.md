```python
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as F
import sympy as sp

# Audit the mathematical meaning of the independently replayed tape:
# verify the projection identities for every witness rule, bound integer
# intermediates in the checker, and verify exact sharpness from definitions.
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)

labels=[v for v in product((-1,0,1),repeat=3) if v>(0,0,0)]
labels += [neg(v) for v in labels]
rules=set()
for i,n in enumerate(labels[:13]):
    m=[j for j,v in enumerate(labels) if dot(n,v)==1]
    for g in combinations(m,3):
        a,b,c=(labels[k] for k in g)
        if dot(a,cross(b,c)): rules.update([((i,),g),(g,(i,))])
for p in combinations(range(26),2):
    if p>tuple(sorted((i+13)%26 for i in p)):continue
    m=[j for j in range(26) if all(dot(labels[i],labels[j])==1 for i in p)]
    rules.update((p,t) for t in combinations(m,2))

extra=set(labels)
types=Counter()
for pp,mm in rules:
    P,M=[[labels[i] for i in t] for t in (pp,mm)]
    types[len(P),len(M)]+=1
    assert all(dot(p,m)==1 for p in P for m in M)
    if len(P)==len(M)==2:
        u,v=sub(P[1],P[0]),sub(M[1],M[0])
        extra.update((u,v,neg(u),neg(v)))
        assert any(u) and any(v)
        assert dot(u,v)==dot(P[0],v)==dot(M[0],u)==0
        # These identities survive B and B^-T. The line projections x,y
        # are perpendicular to BOTH nonzero, mutually perpendicular
        # directions. Their common perpendicular has dimension one, and
        # x.y=1 by affine pairing. Thus y=x/(x.x), with no division by
        # an interval and no assumption about strict barycentric weights.
    else:
        n,=(P if len(P)==1 else M)
        tri=(M if len(P)==1 else P)
        a,b,c=tri
        co=(cross(b,c),cross(c,a),cross(a,b))
        d=dot(a,co[0]); assert d!=0
        extra.update(tuple(x if d>0 else -x for x in r) for r in co)
        # For every real w, these are the exact Cramer identities:
        # tri * (co*w) = d*w and 1^T co*w = d*n.w.
        assert all(sum(tri[t][i]*co[t][j] for t in range(3))==d*int(i==j)
                   for i,j in product(range(3),repeat=2))
        assert tuple(map(sum,zip(*co)))==tuple(d*x for x in n)
        # Apply w=B^T B n (swap B and B^-T for a dual singleton).
        # The checked Gram signs give nonnegative weights. Normalizing by
        # n.w>0 puts the reciprocal radial point in the opposite triangle.
assert sum(types.values())==976
print("Exact rule audit (primal x dual):",dict(sorted(types.items())))

# Quaternion cap: for homogeneous quaternions q,t, trace of the relative
# rotation is 4(q.t)^2/(|q|^2|t|^2)-1. Verify this as a polynomial identity,
# not at sampled orientations. The angle to intermediate points is bounded
# by the worst corner: a positive-scalar circular cone is convex.
def mat(q):
    w,x,y,z=q
    return sp.Matrix([[w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)],
                      [2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)],
                      [2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z]])
q=sp.symbols("q:4");t=sp.symbols("t:4")
A,T=mat(q),mat(t)
assert (A.T*A-sp.eye(3)*dot(q,q)**2).applyfunc(sp.expand)==sp.zeros(3)
assert sp.expand((A.T*T).trace()-4*dot(q,t)**2+dot(q,q)*dot(t,t))==0
# For fixed norm bound M, u*cos(theta)+sqrt(M^2-u^2)*sin(theta)
# increases for 0<=u<=M*cos(theta). In this range the squared derivative
# comparison reduces to M^2*cos(theta)^2-u^2 >= 0.
u,m,c=sp.symbols("u m c")
assert sp.expand(c*c*(m*m-u*u)-u*u*(1-c*c)-(m*m*c*c-u*u))==0
print("Exact quaternion relative-angle and support-cap identities verified.")

# Absolute intermediate bounds for the turn-17 checker. U is the exact
# shape denominator, D its image scale, Fcap its angle scale. All matrix
# entries in a real shape image interval are <=3*M times the label scale:
# the limiting expression is (1+1/2+(1/2)(1+1/2))/(3/4)=3.
U,D,Fcap,Nmax=73728,2**18,2**26,4096
M=max(abs(x) for v in extra for x in v)
assert F(1)+F(1,2)+F(1,2)*(1+F(1,2))==3*F(3,4)
assert F(9,8)*F(3,2)<3 and F(3,2)/F(55,64)<3
image=3*M*D+1
h=7*Nmax*Nmax  # homogeneous (2N,x,y,z), |x|,|y|,|z|<=N
proj=9*image+1  # three entries, each signed-support numerator <=3h
ll_bounds={
    "scaled raw shape numerators":4*M*U*U*D,
    "three-term Gram dot":3*image**2,
    "quaternion norms and twice squared dot":2*h*h,
    "raw quaternion support projection":9*h*image,
    "squared scaled center projection":proj**2,
    "cosine/chord squares":2*Fcap**2,
    "cap support numerator and upward rounding":(proj+3*image+2)*Fcap+Fcap,
    "two direct witness bounds":(3*image+1)**2,
}
z_bounds={
    "KZ squared radicands":16*U**4,
    "fixed-point quaternion cosine":2*Fcap*h*h,
    "squared cap comparison":max(proj**2,9*image**2)*Fcap**2,
}
assert max(ll_bounds.values())<2**63 and max(z_bounds.values())<2**127
assert 128*648<2**31 and 64*648+20000<2**16 and 64*(-288)+20000>=0
print("Arithmetic audit: max label/Gram coefficient",M,
      "; conservative peak value bits (signed-64 / signed-128 operations):",
      max(ll_bounds.values()).bit_length(),max(z_bounds.values()).bit_length())

# Sharpness: integer-column certificate, including the independent lower
# bound on membrane distance needed for the word "sharp" in the code claim.
B=((3,-2,1),(-2,1,3),(1,3,-2))
signed_det=dot(B[0],cross(B[1],B[2]));det=abs(signed_det)
C=tuple(tuple((1 if signed_det>0 else -1)*x for x in cross(B[i-2],B[i-1])) for i in range(3))
assert all(dot(B[i],C[j])==det*(i==j) for i,j in product(range(3),repeat=2))
def lattice_point(cols,n):return tuple(dot(row,n) for row in zip(*cols))
def systole(cols,other):
    ub=min(sum(map(abs,v)) for v in cols)
    bounds=[ub*max(map(abs,v))//det for v in other]
    lens=Counter(sum(map(abs,lattice_point(cols,n))) for n in
                 product(*(range(-b,b+1) for b in bounds)) if n>(0,0,0))
    return min(lens),bounds,dict(sorted(lens.items()))
P,pb,ph=systole(B,C);Q,qb,qh=systole(C,B)
assert (det,P,Q)==(38,6,19) and P*Q==3*det
print("B, C columns:",B,C,"; D,P,Q",det,P,Q,"; bounds",pb,qb,
      "; spectra up to sign",ph,qh)
e=[(1,0,0),(0,1,0),(0,0,1)]
bclasses=Counter()
for f in product(range(2),repeat=3):
    if not any(f):continue
    if sum(f)%2:
        terms=[(1,(1,1,1))]
    else:
        # The two odd periods are a cyclic rotation of columns 0 and 1.
        i=next(i for i in range(3) if f[i] and f[(i+1)%3])
        j,k=(i+1)%3,(i+2)%3
        terms=[(1,e[i]),(2,e[j]),(1,tuple(x+y for x,y in zip(e[j],e[k])))]
    assert all(dot(n,f)%2 for _,n in terms)
    den=sum(w for w,n in terms)
    means=[F(sum(w*abs(lattice_point(B,n)[j]) for w,n in terms),den) for j in range(3)]
    assert means==[2,2,2]
    bclasses[F(det,max(means))]+=1
assert bclasses=={19:7}
print("All seven membrane classes have lower bound 19; upper bound",Q,
      "; [[114,3,(6,19)]], ratio",F(3*P*Q,114))
```


