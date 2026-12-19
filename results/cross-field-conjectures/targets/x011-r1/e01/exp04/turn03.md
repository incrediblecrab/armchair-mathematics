```python
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, isqrt
from functools import reduce
from sympy import Matrix

# Can the entire cube codebook be simulated with one shared-randomness bit,
# for every measurement axis at once? Use one representative per antipodal
# pair: r0=z and rj=(z+2*sqrt(2)*ej)/3 for an equatorial trine ej.
# A classical encoder table is g=(1,+/-1,+/-1,+/-1). Its negative is
# absorbed in the decoder. Give equal weight to tables in each S3 orbit.
G = [(1,)+g for g in product((1,-1), repeat=3)]
orbits = [[g for g in G if g.count(-1)==k] for k in range(4)]
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

# All normals of possible facets of the four-dimensional response zonotope.
normals=set()
for rows in combinations(G,3):
    R=Matrix(rows)
    d=[int((-1)**j*R[:,[k for k in range(4) if j!=k]].det()) for j in range(4)]
    div=reduce(gcd,d,0)
    if div:
        div*=1 if next(x for x in d if x)>0 else -1
        normals.add(tuple(x//div for x in d))

constraints=set()
for v in normals:
    a=3*v[0]+sum(v[1:])
    K=4*(3*sum(x*x for x in v[1:])-sum(v[1:])**2)
    c=tuple(F(sum(abs(dot(v,g)) for g in orb),len(orb)) for orb in orbits)
    constraints.add((a*a,K,c))
constraints=sorted(constraints)
print("facet directions, symmetry-reduced tests:",len(normals),len(constraints))

# s=t^2. Find affine scaled orbit masses w_k=(2+s)*p_k.
# The required support inequality for normal v is
#       3 sum_k c_k w_k >= 2 sqrt(a^2+K*s).
# Majorize the radical on each interval by a rational affine tangent, then
# solve endpoint feasibility exactly. Linear interpolation certifies EVERY s.
def det3(x,y,z):
    return (x[0]*(y[1]*z[2]-y[2]*z[1])
            -x[1]*(y[0]*z[2]-y[2]*z[0])
            +x[2]*(y[0]*z[1]-y[1]*z[0]))

def endpoint(s,lines):
    # Eliminate w3 using sum w=2+s. All constraints are row.w >= rhs.
    total=2+s
    ineq=[((1,0,0),0),((0,1,0),0),((0,0,1),0),((-1,-1,-1),-total)]
    for c,inter,slope in lines:
        ineq.append((tuple(3*(x-c[-1]) for x in c[:3]),inter+slope*s-3*c[-1]*total))
    for triple in combinations(ineq,3):
        rows,b=zip(*triple)
        x,y,z=zip(*rows)
        D=det3(x,y,z)
        if not D:
            continue
        w=tuple(F(v,D) for v in (det3(b,y,z),det3(x,b,z),det3(x,y,b)))
        if all(dot(a,w)>=h for a,h in ineq):
            return w+(total-sum(w),)

def findcert(lo,hi):
    lines=[]
    for A,K,c in constraints:
        if not (A or K):
            lines.append((c,F(0),F(0)))
            continue
        rad=A+K*(lo+hi)/2
        scale=1<<18
        D=(F(isqrt(A)) if lo==0 and A else
           F(max(1,isqrt(rad.numerator*scale**2//rad.denominator)),scale))
        lines.append((c,D+A/D,K/D))  # 2 sqrt(x) <= D+x/D
    x=endpoint(lo,lines)
    if x is None:
        return
    y=endpoint(hi,lines)
    if y is not None:
        return x,y

certs=[]
failed=[]
def bisect(lo,hi,depth):
    cert=findcert(lo,hi)
    if cert is not None:
        certs.append((lo,hi,*cert))
    elif depth:
        mid=(lo+hi)/2
        bisect(lo,mid,depth-1)
        bisect(mid,hi,depth-1)
    else:
        failed.append((lo,hi))
bisect(F(0),F(1),5)

# Verify the ORIGINAL squared inequalities, independently of tangent lines.
for lo,hi,x,y in certs:
    assert min(*x,*y)>=0 and sum(x)==2+lo and sum(y)==2+hi
    for A,K,c in constraints:
        b=3*dot(c,tuple(v-u for u,v in zip(x,y)))/(hi-lo)
        a=3*dot(c,x)-b*lo
        points=[lo,hi]
        if b:
            points.append(max(lo,min(hi,(2*K-a*b)/(b*b))))
        assert all((a+b*s)**2>=4*(A+K*s) for s in points)
print("certified intervals, exact total covered s-length, failed leaves:",
      len(certs),sum(hi-lo for lo,hi,*_ in certs),failed)
for cert in certs[:5]:
    print("s interval and endpoint scaled masses:",*cert)
```
