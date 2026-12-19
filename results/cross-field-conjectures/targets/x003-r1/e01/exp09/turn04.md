```python
from itertools import combinations
from collections import defaultdict
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

# Audit the geometric certificates used in the joint cover, including on
# the boundary of the simplex. All sign tests are on polynomial coefficients.
K, u, v, w = ring("u,v,w", ZZ)
m = u+v+w
zero = (K.zero,)*3

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def dot(x,y): return sum((a*b for a,b in zip(x,y)), K.zero)
def cross(x,y):
    return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
def total(xs):
    a=zero
    for x in xs: a=add(a,x)
    return a

P = [(m,u-m,u),(v,m,v-m),(w-m,w,m)]
H = [cross(P[(i+1)%3],P[(i+2)%3]) for i in range(3)]
det = dot(P[0],H[0])
P.append(sub(zero,total(P)))
H.append(zero)
assert all(det.get(e,0)>0 for e in ((3,0,0),(0,3,0),(0,0,3)))
assert min(det.values())>0

stats=defaultdict(list)
def nonnegative(poly,label):
    assert all(c>=0 for c in poly.values()), (label,poly)
    stats[label].append(min(poly.values()) if poly else 0)

def pairing(pr,du):
    assert all(dot(p,d)==det for p in pr for d in du)

faces=0
for mask in range(1,8):
    A=[i for i in range(4) if (mask>>i)&1]
    B=[i for i in range(4) if i not in A]
    p=total(P[i] for i in A)
    pairing([p],[sub(H[i],H[j]) for i in A for j in B])
    # Positive and negative masses, each totaling p.p, give a convex
    # combination of the dual edges equal to det*p/(p.p).
    s=[dot(p,b) for b in P]
    assert sum(s[i] for i in A)==dot(p,p)==-sum(s[j] for j in B)
    assert total(tuple(s[i]*x for x in H[i]) for i in range(4))==tuple(det*x for x in p)
    for i in A: nonnegative(s[i],"primal vertex")
    for j in B: nonnegative(-s[j],"primal vertex")
    faces+=1

for i,j in combinations(range(4),2):
    k,l=[h for h in range(4) if h not in (i,j)]
    f=sub(H[i],H[j])
    pairing([P[i],add(P[i],P[k]),add(P[i],P[l]),total([P[i],P[k],P[l]])],[f])
    # Reciprocal point det*f/(f.f) is on the primal parallelogram
    # iff the two free interpolation parameters belong to [0,1].
    s=[dot(f,sub(h,H[j])) for h in H]
    assert s[i]==dot(f,f) and s[j]==0
    assert total(tuple(s[t]*x for x in P[t]) for t in range(4))==tuple(det*x for x in f)
    for t in (k,l):
        nonnegative(s[t],"dual vertex")
        nonnegative(s[i]-s[t],"dual vertex")
    faces+=1

for i in range(4):
    for l in range(4):
        if i==l: continue
        j,k=[h for h in range(4) if h not in (i,l)]
        p,e=P[i],P[l]
        f,g=sub(H[i],H[j]),sub(H[j],H[k])
        pairing([p,add(p,e)],[f,add(f,g)])
        assert dot(e,g)==0
        # The perpendicular feet are on both segments. Each foot is
        # perpendicular to both segment directions, so the feet are parallel.
        for b,d in ((p,e),(f,g)):
            nonnegative(-dot(b,d),"edge pair")
            nonnegative(dot(add(b,d),d),"edge pair")
        faces+=1

assert faces==25
print("Reciprocal face pairs verified on the closed simplex:",faces)
print("det(m B) =",det)
for key,values in stats.items():
    print(key,"polynomial sign tests:",len(values),
          "smallest nonzero coefficient:",min(x for x in values if x))
print("All 25 common-orthant tests in the joint cover have valid reciprocal witnesses.")
```
