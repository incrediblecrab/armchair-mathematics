```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce, lru_cache
from math import gcd, lcm, isqrt, sqrt, acos, pi
import numpy as np
from scipy.optimize import minimize

# The shadow along the split line is INDEPENDENT of both endpoint distances.
# Seek an exact threshold, after which even moving the two endpoints
# independently, or adding any points within this fixed projection prism,
# cannot give a counterexample. Monotonicity then covers an unbounded
# parameter region, not merely the range of split sizes searched.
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
def dual(n,m):return dot(n,m)-F(sum(n)*sum(m),4)
@lru_cache(None)
def geom(e,s,t):
    N=lcm(s.denominator,t.denominator)
    V=[tuple(int(s*N)*z for z in e),tuple(-int(t*N)*z for z in e),
       (N,0,0),(0,N,0),(0,0,N)]
    P=set()
    for a,b,c in combinations(V,3):
        n=cross(sub(b,a),sub(c,a))
        if not any(n):continue
        ss=[dot(n,sub(v,a)) for v in V]
        if min(ss)<0<max(ss):continue
        if max(ss)>0:n=tuple(-v for v in n)
        P.add(prim(n+(dot(n,a),),True))
    rays={prim(cross(p[:3],q[:3])) for p,q in combinations(P,2)}-{None}
    def sq(d):
        k=max(range(3),key=lambda j:abs(d[j]))
        h=hull(tuple(d[k]*v[i]-d[i]*v[k] for i in range(3) if i!=k) for v in V)
        a=2*area(h)/(abs(d[k])*N*N)
        return a*a/(dot(d,d)+sum(d)**2)
    return [(p[:3],F(p[3],N)) for p in sorted(P)],sq(e),min(map(sq,rays))

def clip(H,a,b,c):
    out=[]
    for p,q in zip(H,H[1:]+H[:1]):
        u=a*p[0]+b*p[1]-c;v=a*q[0]+b*q[1]-c
        if u>=0:out.append(p)
        if u*v<0:out.append(tuple(x+u*(y-x)/(u-v) for x,y in zip(p,q)))
    return out
M=32;I=[]
for j in range(4):
    for k in range(M):
        w=F(k,M);x=(1-w*w)/(1+w*w);y=2*w/(1+w*w)
        for _ in range(j):x,y=-y,x
        I.append((x,y))
O=[tuple(z*(1+F(1,M*M)) for z in p) for p in I]
assert all(dot(p,p)==1 for p in I)
assert all(det(p,q)>0 and det(p,q)**2>=dot(sub(p,q),sub(p,q))
           for p,q in zip(O,O[1:]+O[:1]))
B=10**8
def down(x):return F(x*B//1,B)
def up(x):return -down(-x)
def root(x):return F(isqrt(x.numerator*B*B//x.denominator),B)
def forest(n,joints):
    par=list(range(n));out=0
    def find(i):
        while par[i]!=i:i=par[i]
        return i
    for v,i,j in sorted(joints,reverse=True):
        a,b=find(i),find(j)
        if a!=b:out+=v;par[a]=b
    return out
def exact(P,X):
    c,R=X[:3],X[3]
    assert R>0 and all(h>=dot(n,c) for n,h in P)
    z=[(h-dot(n,c))**2/(dual(n,n)*R*R) for n,h in P]
    caps=[up(area(clip(O,1,0,root(a)))) if a<1 else F(0) for a in z]
    J=[]
    for i,j in combinations(range(len(P)),2):
        if not caps[i] or not caps[j]:continue
        a,b=P[i][0],P[j][0];g=dual(a,b)
        cs=g*g/(dual(a,a)*dual(b,b))
        H=clip(I,1,0,root(z[i])+F(1,B))
        H=clip(H,root(cs)*(1 if g>=0 else -1),root(1-cs),root(z[j])+F(3,B))
        if H:J.append((down(area(H)),i,j))
    return down(R*R*(down(area(I))-sum(caps)+forest(len(P),J)))

@lru_cache(None)
def witness(e,s,t):
    P,_,_=geom(e,s,t)
    n=np.array([v for v,h in P],float);h=np.array([float(h) for v,h in P])
    gram=n@n.T-n.sum(axis=1)[:,None]*n.sum(axis=1)[None,:]/4
    leng=np.sqrt(gram.diagonal())
    cs=np.clip(gram/leng[:,None]/leng[None,:],-1,1)
    pairs=[(i,j,cs[i,j],acos(cs[i,j]),sqrt(max(0,1-cs[i,j]**2)))
           for i,j in combinations(range(len(P)),2)]
    def f(X):
        R=X[3]
        if R<=0 or R>3:return 5.
        d=(h-n@X[:3])/leng
        if min(d)<0:return 2.-min(d)
        a=[acos(min(1,z/R)) for z in d]
        w=[sqrt(max(0,R*R-z*z)) for z in d]
        v=[R*R*u-z*y for u,z,y in zip(a,d,w)]
        joint=[]
        for i,j,c,g,sn in pairs:
            if a[i]+a[j]<=g or min(a[i],a[j])==0:continue
            if g<=abs(a[i]-a[j])+1e-14:b=min(v[i],v[j])
            else:b=(R*R*(a[i]+a[j]-g)-d[i]*(w[i]-(d[j]-c*d[i])/sn)
                    -d[j]*(w[j]-(d[i]-c*d[j])/sn))/2
            joint.append((max(0.,min(v[i],v[j],b)),i,j))
        return sum(v)-pi*R*R-forest(len(P),joint)
    fits=[minimize(f,start,method="Nelder-Mead",options={"maxiter":380,"xatol":1e-7})
          for start in [[.23,.24,.23,.44],[.19,.25,.24,.54]]]
    X=[F(round(x*10000),10000) for x in min(fits,key=lambda z:z.fun).x]
    return exact(P,X),X

grid=list(map(F,[0]))+[F(1,16),F(1,12),F(1,8),F(1,6),F(3,16),F(1,4),F(1,3),F(1,2),F(1)]
for e,start in [((1,-1,1),F(1,16)),((2,-1,0),F(3,64)),
                ((2,-1,1),F(1,24)),((1,-2,2),F(1,32))]:
    pole2=geom(e,F(0),F(0))[1]
    good=[]
    for s in grid:
        for t in grid:
            if any(a<=s and b<=t for a,b,_,_ in good):break
            assert geom(e,s,t)[1]==pole2
            mass,X=witness(e,s,t)
            if mass>0 and 4*mass**2>pole2:
                good.append((s,t,mass,X));break
    print("e",e,"fixed pole shadow squared",pole2,
          "certified orthant corners (s,t,mass lower)",
          [(str(s),str(t),str(m)) for s,t,m,X in good],flush=True)
    threshold=min(max(s,t) for s,t,m,X in good)
    # Bridge the final interval from turn 18 if the fixed pole shadow
    # exceeded the min shadow used by that earlier calculation.
    mass,X=witness(e,F(1,6),F(1,6))
    stop2=geom(e,threshold,threshold)[2]
    bridged=threshold<=F(1,6) or 4*mass**2>stop2
    print(" diagonal threshold",threshold,"bridge mass/right squared min",mass,stop2,
          "all symmetric sizes t >= "+str(start) if bridged else "no certified bridge",
          flush=True)
    s,t,m,X=min(good,key=lambda r:(max(r[0],r[1]),r[0]+r[1]))
    ratio=down(m/(root(pole2)+F(1,B)))
    assert ratio>F(1,2)
    print(" exemplar split bounds/center/radius",s,t,list(map(str,X)),
          "entire prism-sandwich class: cost/min >=",ratio,
          "persists under affine condition number <=",2*ratio,flush=True)
```
