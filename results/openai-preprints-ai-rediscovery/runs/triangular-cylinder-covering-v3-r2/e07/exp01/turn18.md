```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce, lru_cache
from math import gcd, isqrt

# Turn the exploratory ball certificates into exact exclusions on continuous
# intervals of split sizes. K(t)=conv(+/-t*e,e1,e2,e3) increases with t.
# A mass bound at the LEFT endpoint applies throughout the interval; compare
# it against the actual minimum shadow at the RIGHT endpoint.
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(d,signed=False):
    g=reduce(gcd,d,0)
    if not g:return None
    if not signed and next(x for x in d if x)<0:g=-g
    return tuple(x//g for x in d)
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
def area(h):
    return F(sum(det(a,b) for a,b in zip(h,h[1:]+h[:1])),2)
def clip(poly,a,b,c): # retain a*x+b*y >= c
    h=[]
    for p,q in zip(poly,poly[1:]+poly[:1]):
        u=a*p[0]+b*p[1]-c;v=a*q[0]+b*q[1]-c
        if u>=0:h.append(p)
        if u*v<0:h.append(tuple(x+u*(y-x)/(u-v) for x,y in zip(p,q)))
    return h

M=32
inside=[]
for j in range(4):
    for k in range(M):
        t=F(k,M);x=(1-t*t)/(1+t*t);y=2*t/(1+t*t)
        for _ in range(j):x,y=-y,x
        inside.append((x,y))
outside=[tuple(v*(1+F(1,M*M)) for v in p) for p in inside]
assert all(dot(p,p)==1 for p in inside)
assert all(det(p,q)>0 and det(p,q)**2>=dot(sub(p,q),sub(p,q))
           for p,q in zip(outside,outside[1:]+outside[:1]))
B=10**8
def rd(x):return F(x*B//1,B)
def ru(x):return -rd(-x)
def sqrtlo(x):
    assert x>=0
    return F(isqrt(x.numerator*B*B//x.denominator),B)
def sqrthi(x):return sqrtlo(x)+F(1,B)
def dual(n,m):return dot(n,m)-F(sum(n)*sum(m),4)

@lru_cache(None)
def geom(t,e):
    N=t.denominator;k=t.numerator
    V=[tuple(k*x for x in e),tuple(-k*x for x in e),(N,0,0),(0,N,0),(0,0,N)]
    P=set()
    for a,b,c in combinations(V,3):
        n=cross(sub(b,a),sub(c,a))
        if not any(n):continue
        ss=[dot(n,sub(v,a)) for v in V]
        if min(ss)<0<max(ss):continue
        if max(ss)>0:n=tuple(-x for x in n)
        P.add(prim(n+(dot(n,a),),True))
    P=sorted(P)
    rays={prim(cross(p[:3],q[:3])) for p,q in combinations(P,2)}-{None}
    def sq(d):
        k=max(range(3),key=lambda j:abs(d[j]))
        h=hull(tuple(d[k]*v[i]-d[i]*v[k] for i in range(3) if i!=k) for v in V)
        # G=I+11^T has physical determinant factor 2.
        a=2*area(h)/(abs(d[k])*N*N)
        return a*a/(dot(d,d)+sum(d)**2)
    return [(p[:3],F(p[3],N)) for p in P],min(map(sq,rays))

def mass_lower(P,center,R):
    normals=[n for n,h in P]
    dsq=[(h-dot(n,center))**2/(dual(n,n)*R*R) for n,h in P]
    assert all(h>=dot(n,center) for n,h in P)
    # In the disk projected onto the span of two facet normals the ball
    # measure is exactly Lebesgue area. Use an OUTER polygon for singles
    # and an INNER polygon for joint violations; all lengths in units R.
    caps=[ru(area(clip(outside,1,0,sqrtlo(z)))) if z<1 else F(0) for z in dsq]
    overlap=[]
    for i,j in combinations(range(len(P)),2):
        if not caps[i] or not caps[j]:continue
        n,m=normals[i],normals[j]
        g=dual(n,m);cc=g*g/(dual(n,n)*dual(m,m))
        c=sqrtlo(cc)*(1 if g>=0 else -1)
        s=sqrtlo(1-cc)
        # Each component error is <= 1/B; |x|,|y|<=1 inside.
        h=clip(inside,1,0,sqrthi(dsq[i]))
        h=clip(h,c,s,sqrthi(dsq[j])+F(2,B))
        if h:overlap.append((rd(area(h)),i,j))
    # For any forest its edges among k violated facets number at most k-1.
    par=list(range(len(P)))
    def find(i):
        while i!=par[i]:i=par[i]
        return i
    mass=rd(area(inside))-sum(caps)
    for w,i,j in sorted(overlap,reverse=True):
        a,b=find(i),find(j)
        if a!=b:par[a]=b;mass+=w
    return rd(R*R*mass)

centers={
 (1,-1,1):[(2421,2416,2421,4220),(2341,2319,2341,4379),(2248,2275,2248,4525),
            (2201,2330,2201,4543),(2150,2376,2150,4580)],
 (2,-1,0):[(2340,2416,2502,4219),(2197,2359,2480,4354),(2106,2403,2365,4460),
            (2051,2426,2293,4537),(1969,2451,2187,4675)],
 (2,-1,1):[(2343,2413,2424,4267),(2231,2375,2298,4439),(2138,2439,2129,4569),
            (2036,2503,2101,4615),(1916,2560,2085,4693)],
 (1,-2,2):[(2422,2326,2337,4326),(2322,2272,2216,4496),(2154,2306,2204,4603),
            (2066,2286,2213,4698),(1975,2189,2243,4882)]}
ts=[F(1,i) for i in [32,16,10,8,6]]
for e,Z in centers.items():
    cert=[]
    for j in range(6,32):
        l,u=F(j,192),F(j+1,192)
        k=next(i for i in range(4) if ts[i]<=l<=ts[i+1])
        w=(l-ts[k])/(ts[k+1]-ts[k])
        *c,R=[((1-w)*a+w*b)/10000 for a,b in zip(Z[k],Z[k+1])]
        mass=mass_lower(geom(l,e)[0],c,R)
        A2=geom(u,e)[1]
        lower=rd(mass/sqrthi(A2))
        if lower>F(1,2):assert 4*mass**2>A2
        cert.append((l,u,lower,mass,A2))
    suffix=cert[:]
    while suffix and min(x[2] for x in suffix)<=F(1,2):suffix.pop(0)
    if suffix:
        print("split",e,"every t in",suffix[0][0],suffix[-1][1],
              "unrestricted cost/min >=",min(x[2] for x in suffix),
              "intervals",len(suffix),flush=True)
        print("  tightest interval (left,right,ratio LB,mass LB,right min area squared)",
              min(suffix,key=lambda x:x[2]),flush=True)
    else:print("no certified suffix",e)
```
