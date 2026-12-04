```python
from fractions import Fraction as F
from itertools import combinations, product
from functools import reduce
from math import gcd

# Uniform small-split obstruction, not restricted to any repair axes or cell mesh.
# Work with N=1, G=I+11^T, omitting the common physical determinant from areas
# and volume. Two split endpoints lie in [-delta,delta]^3 and their segment
# contains the old vertex 0; they need not be symmetric. Keep the two original
# bases with ANY common separator t in [0,1]. Denote by Y,Z the depths of the
# negative y,z excursions, and S=Y+Z.
delta=F(1,40)
r=1/(1-3*delta)
D=1+F(5,2)*delta
assert (F(5,2))**2>=6  # ||v||_G/sqrt(2) <= sqrt(6)*delta
assert 5*delta<=D     # also bounds the split-to-split diameter
assert 2*delta*(1+r*delta)<1

# In the chart along d=(1,rY,rZ), B,C,D project to the triangle with corners
# (-rY,-rZ),(1,0),(0,1). A split endpoint v satisfies its first side inequality
# rY+(1+rZ)*v_y-rY*(v_x+v_z)>=0 since v_y>=-Y and 1+3*r*delta=r;
# interchange y,z for the second. Its coordinate sum <=2*delta*(1+r*delta).
# Thus A_min/A_seed <= sqrt(2)*(1+rS)/||d||_G <= 1+rS/2,
# because ||d||_G^2 >= 2*(1+rS/2)^2.
assert 1+3*r*delta==r

# Negative-y excursion tetrahedron conv(split_y,0,B,D) and negative-z
# excursion tetrahedron conv(split_z,0,B,C) have disjoint interiors. If
# the split endpoints agree this is the usual visible-face decomposition;
# otherwise the excursions are on opposite rays and each has the other
# coordinate nonnegative. Their respective volumes are Y/6,Z/6.
# In each, level y+z has vertex values 0,0,1,h with h<=2*delta.
# The portion above t has relative volume <= (1-t)^3/(1-h): contain it
# in the tetrahedral cone at level-1 vertex clipped by level t, even if
# the intersection on the ray through the h-vertex lies past that vertex.
# Everything below t is missed by both kept bases. Fubini with the diameter
# bound sqrt(2)*D gives repair cost in seed units A_seed=1/(2*sqrt(2))
# at least S*(1-(1-t)^3/(1-2*delta))/(3*D).
#
# Write u=|t-1/2|. On [0,1/2], (1/2+u)^3 <= 1/8+7u/4 by convexity.
# The kept cost in seed units is 1/2+2u^2. The excess over A_min/2
# is therefore >= 2u^2+S*(c0-c1*u)
# = 2*(u-S*c1/4)^2 + S*(c0-S*c1^2/8).
c0=(1-F(1,8)/(1-2*delta))/(3*D)-r/4
c1=F(7,4)/((1-2*delta)*3*D)
margin=c0-2*delta*c1**2/8
assert margin>0
print("uniform split radius",delta,"c0,c1",c0,c1,"strict excess per Y+Z",margin)

# Now retest the larger symmetric perturbations from turn 7, without assuming
# the small-split radius. Compute min brightness independently on facet-pair
# rays. Add the volumes of disjoint missed tetrahedral portions before Fubini.
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(d):
    g=reduce(gcd,d,0)
    if not g:return None
    if next(x for x in d if x)<0:g=-g
    return tuple(x//g for x in d)
def norm2(d):return dot(d,d)+sum(d)**2
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def hull(S):
    S=sorted(set(S))
    def half(it):
        h=[]
        for p in it:
            while len(h)>1 and det(sub(h[-1],h[-2]),sub(p,h[-2]))<=0:h.pop()
            h.append(p)
        return h
    return half(S)[:-1]+half(reversed(S))[:-1]
def area_sq(V,d):
    k=max(range(3),key=lambda j:abs(d[j]))
    H=hull(tuple(d[k]*v[i]-d[i]*v[k] for i in range(3) if i!=k) for v in V)
    a=F(sum(det(x,y) for x,y in zip(H,H[1:]+H[:1])),2*abs(d[k]))
    return a*a/norm2(d)
def min_area_sq(V):
    normals=set()
    for a,b,c in combinations(V,3):
        h=cross(sub(b,a),sub(c,a))
        if not any(h):continue
        ss=[dot(h,sub(v,a)) for v in V]
        if min(ss)>=0 or max(ss)<=0:normals.add(prim(h))
    rays={prim(cross(p,q)) for p,q in combinations(normals,2)}-{None}
    return min(area_sq(V,d) for d in rays)
def sqrt_sum_gt(a,b,c):
    return a+b>c or 4*a*b>(c-a-b)**2
def test(N,e):
    V=[e,tuple(-x for x in e),(N,0,0),(0,N,0),(0,0,N)]
    A2=min_area_sq(V)
    diam2=max(norm2(sub(a,b)) for a,b in combinations(V,2))
    ans=[]
    for offset in [F(-1,2),F(0),F(1,2)]:
        t=F(F(N,2)+offset,N)
        C2=F(N**4,8)*(t*t+(1-t)**2)**2
        if 4*C2>=A2:continue
        vols=[]
        for i in range(3):
            if not e[i]:
                vols.append(F(0));continue
            s=-1 if e[i]>0 else 1
            h=F(s*(e[1]+e[2]),N)
            w=1-t
            assert h<t<1
            # For the x tetrahedron the upper portion is missed, with vertex
            # levels (0,h,1,1). For the y,z ones the lower portion is missed.
            frac=(3*w*w-w**3*(1+1/(1-h)))/(1-h) if i==0 else 1-w**3/(1-h)
            vols.append(F(N*N*abs(e[i]),6)*frac)
        v2=sum(vols)**2/diam2
        ans.append((sqrt_sum_gt(4*C2,4*v2,A2),e,offset,A2,C2,v2))
    return ans
res=[]
for e in product(range(-2,3),repeat=3):
    if not min(e)<0<max(e) or next(x for x in e if x)<0 or e[1]>e[2]:continue
    if reduce(gcd,e,0)==1:res.extend(test(16,e))
print("positive-budget tests",len(res),"multi-wing arbitrary-repair exclusions",
      sum(v[0] for v in res))
print("remaining",[(e,t) for ok,e,t,*_ in res if not ok])
print("formerly weakest",next(v for v in res if v[1:3]==((1,-1,1),0)))
```
