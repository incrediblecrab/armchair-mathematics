```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, permutations
from math import comb
import numpy as np
from scipy.optimize import linprog

# First check simple orbit masses for the whole cube and for the unrotated
# meridian squares. Both have only four distinct antipodal pairs.
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def signed_perms(p):
    for v in set(permutations(p)):
        for w in product(*[((x,-x) if x else (0,)) for x in v]):
            yield w

def quadok(c,b,a):
    return (c >= 0 and c+b+a >= 0 and
            (not (-2*a < b < 0) or 4*a*c >= b*b))

G4=[(1,)+w for w in product((-1,1),repeat=3)]
V4={v for p in [(0,0,1,1),(1,1,1,1)] for v in signed_perms(p)
    if next(x for x in v if x)>0}
for name in ("cube","unrotated squares"):
    for v in V4:
        coeff=[]
        for k in range(4):
            orb=[w for w in G4 if w.count(-1)==k]
            coeff.append(F(sum(abs(dot(v,w)) for w in orb),len(orb)))
        z=sum(v[1:])
        b=3*dot(v[1:],v[1:])-z*z
        if name=="cube":
            # Scaled masses at s=0,1; interpolate linearly, s=t^2.
            w0,w1=(0,2,0,0),(F(1,2),1,F(3,2),0)
            A,B,L=(3*v[0]+z)**2,4*b,3
        else:
            w0,w1=(0,1,1,0),(0,F(3,2),F(3,2),0)
            A,B,L=v[0]**2,F(b,2),1
        u=L*dot(coeff,w0)
        k=L*dot(coeff,w1)-u
        assert quadok(u*u-4*A,2*u*k-4*B,k*k)
    print(name,": simple affine weights pass all",len(V4),"normals on 0 <= t <= 1")

# Now cover a continuum of square rotations AND channel parameters.
# h=tan(theta/2) in [0,1/2] includes the fundamental rotation interval.
# Use the seven exhaustive six-dimensional normal patterns from turn 4.
patterns=[(0,0,0,0,1,1),(0,0,1,1,1,1),(0,1,1,1,1,2),(1,1,1,1,1,1),
          (1,1,1,1,1,3),(1,1,1,1,2,2),(1,1,1,2,2,3)]
def canon(v):
    pairs=tuple(zip(v[::2],v[1::2]))
    return min(tuple(sorted(pairs)),tuple(sorted((-a,-b) for a,b in pairs)))
V=[tuple(x for pair in p for x in pair)
   for p in sorted({canon(v) for pat in patterns for v in signed_perms(pat)})]
groups={}
for g in product((-1,1),repeat=5):
    w=(1,)+g
    groups.setdefault(canon(w),[]).append(w)
groups=list(groups.values())
assert all(6%len(g)==0 for g in groups)
H=np.array([[sum(abs(dot(v,w)) for w in g)*(6//len(g)) for g in groups]
            for v in V],dtype=np.int64)
V=np.array(V,dtype=object)
va,vb=V[:,::2],V[:,1::2]
sa,sb=va.sum(axis=1),vb.sum(axis=1)
assert H.shape==(596,10)
D=1<<36

# Degree-four Bernstein coefficients of products of degree-two polynomials,
# multiplied by six. All coefficients are integers throughout.
def mul(x,y):
    return [sum((6*comb(2,i)*comb(2,k-i)//comb(4,k))*x[i]*y[k-i]
                for i in range(max(0,k-2),min(2,k)+1)) for k in range(5)]

@lru_cache(maxsize=32)
def angular(j,d):
    # h lies between j/d and (j+1)/d. These are homogeneous degree-two
    # Bernstein controls for 1-h^2, 2h, 1+h^2, scaled by d^2.
    e=[j*j,j*(j+1),(j+1)**2]
    C=[d*d-x for x in e]
    S=[2*d*j,d*(2*j+1),2*d*(j+1)]
    L=[d*d+x for x in e]
    z=[c*sa-s*sb for c,s in zip(C,S)]
    b=[s*va+c*vb for c,s in zip(C,S)]
    bs=[p.sum(axis=1) for p in b]
    A=4*np.array(mul(z,z),dtype=object)
    B=2*np.array([3*p.sum(axis=1)-q for p,q in zip(mul(b,b),mul(bs,bs))],
                 dtype=object)
    L2=np.array(mul(L,L),dtype=object)[:,None]
    return A,B,L2

def propose(A,B,L2,i,q):
    # Common weights for the entire angular interval at this endpoint in s.
    rhs2=np.asarray((q*A+i*B)/L2,dtype=float).max(axis=0)/q
    rhs=6*np.sqrt(np.maximum(rhs2,0))/(2+i/q)
    lp=linprog(np.ones(H.shape[1]),A_ub=-H,b_ub=-rhs,
               bounds=(0,None),method="highs")
    if not lp.success:
        return None
    w=np.floor(np.maximum(lp.x,0)*D).astype(np.int64)
    extra=D-int(w.sum())
    if extra<0:
        return None
    w+=extra//len(w)
    w[:extra%len(w)]+=1
    assert min(w)>=0 and w.sum()==D
    return (H@w).astype(object)

def testcell(j,d,i,q):
    A,B,L2=angular(j,d)
    l=propose(A,B,L2,i,q)
    r=propose(A,B,L2,i+1,q)
    if l is None or r is None:
        return "angle"
    u=(2*q+i)*l
    k=(2*q+i+1)*r-u
    const=L2*u*u-36*D**2*q*(q*A+i*B)
    linear=2*L2*u*k-36*D**2*q*B
    sq=L2*k*k
    if np.any(const<0) or np.any(const+linear+sq<0):
        return "angle"
    mask=(-2*sq<linear)&(linear<0)
    if np.any(4*sq[mask]*const[mask]<linear[mask]**2):
        return "channel"
    # Every angular Bernstein coefficient is nonnegative for every s in
    # the cell. Nonnegativity of the Bernstein basis proves the inequality.
    return "pass"

for q0 in (2,4,8,16):
    stack=[(0,2,1,q0)]
    cells=trials=0
    area=F(0)
    while stack and trials<2400:
        j,d,i,q=stack.pop()
        result=testcell(j,d,i,q)
        trials+=1
        if result=="pass":
            cells+=1
            area+=F(1,d*q)
        elif result=="angle" and d<65536:
            stack.extend([(2*j,2*d,i,q),(2*j+1,2*d,i,q)])
        elif result=="channel" and q<8192:
            stack.extend([(j,d,2*i,2*q),(j,d,2*i+1,2*q)])
    print("s band",F(1,q0),F(2,q0),"certified angular-channel area fraction",
          2*q0*area,"rectangles",cells,"trials",trials,flush=True)
```
