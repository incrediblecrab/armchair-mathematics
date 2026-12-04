```python
from fractions import Fraction as F
from itertools import combinations, product
from functools import reduce
from math import gcd,lcm,sqrt

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(d,signed=False):
    m=lcm(*(F(x).denominator for x in d))
    a=tuple(int(x*m) for x in d)
    g=reduce(gcd,a,0)
    if not g:return None
    if not signed and next(x for x in a if x)<0:g=-g
    return tuple(x//g for x in a)
def planes(V):
    P=set()
    for a,b,c in combinations(V,3):
        n=cross(sub(b,a),sub(c,a))
        if not any(n):continue
        h=prim(n+(-dot(n,a),),True)
        s=[dot(h[:3],v)+h[3] for v in V]
        if min(s)>=0:P.add(h)
        elif max(s)<=0:P.add(tuple(-x for x in h))
    return sorted(P)
def vertices(P):
    V=set()
    for p,q,r in combinations(P,3):
        a,b,c=p[:3],q[:3],r[:3]
        u,v,w=cross(b,c),cross(c,a),cross(a,b)
        h=dot(a,u)
        if not h:continue
        x=tuple(F(-p[3]*u[i]-q[3]*v[i]-r[3]*w[i],h) for i in range(3))
        if all(dot(s[:3],x)+s[3]>=0 for s in P):V.add(x)
    return sorted(V)
def det2(a,b):return a[0]*b[1]-a[1]*b[0]
def hull(S):
    S=sorted(set(S))
    def half(it):
        h=[]
        for p in it:
            while len(h)>1 and det2(sub(h[-1],h[-2]),sub(p,h[-2]))<=0:h.pop()
            h.append(p)
        return h
    return half(S)[:-1]+half(reversed(S))[:-1]
def len2(d):return dot(d,d)+sum(d)**2
def features(V,P):
    if len(V)<4:return None
    center=tuple(F(sum(v[i] for v in V),len(V)) for i in range(3))
    normals=[];volume=F(0)
    for p in set(P):
        Z=[v for v in V if dot(p[:3],v)+p[3]==0]
        if len(Z)<3:continue
        k=max(range(3),key=lambda j:abs(p[j]))
        h=hull(tuple(v[j] for j in range(3) if j!=k) for v in Z)
        ar=sum(det2(a,b) for a,b in zip(h,h[1:]+h[:1]))
        if not ar:continue
        f=F(ar,abs(p[k]))
        normals.append(tuple(x*f for x in p[:3]))
        volume+=f*(dot(p[:3],center)+p[3])/6
    if not volume:return None
    def br(d):return sum(abs(dot(n,d)) for n in normals)/2
    rays={prim(cross(a,b)) for a,b in combinations(normals,2)}-{None}
    B,d=min((br(d)**2/(4*len2(d)),d) for d in rays)
    diam2=max(len2(sub(v,w)) for v,w in combinations(V,2))
    return B,d,volume**2/diam2

def gt_sqrt_sum(x,y,z):
    # sqrt(x)+sqrt(y)>sqrt(z) for nonnegative rational arguments
    return x+y>z or 4*x*y>(z-x-y)**2

def bench(N,e,delta):
    # Replace the old vertex 0 by BOTH e and -e; 0 is now their midpoint.
    # The original seed cylinders use axes (1,0,0) and (0,1,-1),
    # and are therefore not the split bipyramid's pole/side decomposition.
    V=[e,tuple(-x for x in e),(N,0,0),(0,N,0),(0,0,N)]
    P=planes(V)
    if len(vertices(P))!=5:return
    whole=features(V,P)
    K2=whole[0]
    A2=F(N**4,8)
    if K2<=A2:return
    T=F(N,2)+delta
    cost2=A2*((T/N)**2+(1-T/N)**2)**2
    if 4*cost2>=K2:return
    # In the bottom half, precisely the negative y and z wings are missing.
    # In the top half, precisely the negative x wing is missing:
    # the whole body still satisfies x+y+z<=N. Ignore a wing lying entirely
    # in the separating plane or coordinate plane (not actually missing).
    caps=[]
    for i,lev in [(1,(0,-1,-1,T)),(2,(0,-1,-1,T)),(0,(0,1,1,-T))]:
        Q=sorted(set(P+[prim(lev,True),tuple(-int(i==j) for j in range(3))+(0,)]))
        W=vertices(Q)
        if not W or min(v[i] for v in W)>=0:continue
        feat=features(W,Q)
        if feat:caps.append(feat)
    gap=sqrt(K2)/2-sqrt(cost2)
    volbound=max(h[2] for h in caps)
    # Exact obstruction to ANY disconnected multi-axis repairs of the
    # fixed seed bases: an uncovered solid of volume V and diameter D
    # costs >=V/D by Fubini; the clipping boundaries have volume zero.
    excluded=gt_sqrt_sum(4*cost2,4*volbound,K2)
    # Conversely a single cheapest cylinder for each wing is a valid
    # full cover (closure handles the boundaries).
    ratio=(sqrt(cost2)+sum(sqrt(h[0]) for h in caps))/sqrt(K2)
    return (ratio, sqrt(volbound)/gap,excluded,N,e,delta,K2,cost2,
            [(h[0],h[1],h[2]) for h in caps])

rows=[]
for N in [16]:
    for e in product(range(-2,3),repeat=3):
        if not any(e) or next(x for x in e if x)<0 or e[1]>e[2]:continue
        if reduce(gcd,e,0)!=1 or not(min(e)<0<max(e)):continue
        for delta in [F(-1,2),F(0),F(1,2)]:
            v=bench(N,e,delta)
            if v:rows.append(v)
print("positive-budget distinct split/separator tests",len(rows),
      "arbitrary-repair exclusions by single-wing volume",sum(r[2] for r in rows))
print("lowest certified-feasible three-wing costs (relative to minimum shadow)")
for r in sorted(rows,key=lambda r:r[0])[:5]:print(r)
print("weakest volume obstructions (relative to remaining budget)")
for r in sorted(rows,key=lambda r:r[1])[:5]:print(r)
```
