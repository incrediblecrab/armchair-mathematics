```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce, lru_cache
from collections import defaultdict
from math import gcd, lcm, sqrt

# Independent rail cutoffs a,b leave a genuine unswept slab a<t<b.
# Let repairs share projections between that slab and both split tips.
# For each subset of residual pieces compute the exact cheapest union of
# projections along one candidate axis. Set-partition DP then optimizes
# over ANY number of these disconnected repairs, with no LP rounding.
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(d,signed=False):
    m=lcm(*(F(x).denominator for x in d))
    a=tuple(int(x*m) for x in d);g=reduce(gcd,a,0)
    if not g:return None
    if not signed and next(x for x in a if x)<0:g=-g
    return tuple(x//g for x in a)
def neg(p):return tuple(-x for x in p)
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
def area(h):return F(sum(det(a,b) for a,b in zip(h,h[1:]+h[:1])),2)
@lru_cache(None)
def meet(p,q,r):
    a,b,c=p[:3],q[:3],r[:3]
    X,Y,Z=cross(b,c),cross(c,a),cross(a,b);D=dot(a,X)
    if not D:return None
    s=1 if D>0 else -1
    h=tuple(-s*(p[3]*X[i]+q[3]*Y[i]+r[3]*Z[i]) for i in range(3))+(abs(D),)
    g=reduce(gcd,h)
    return tuple(v//g for v in h)
def solid(P):
    P=sorted(set(P));W=set()
    for ps in combinations(P,3):
        h=meet(*ps)
        if h and all(dot(p,h)>=0 for p in P):W.add(h)
    if len(W)<4:return []
    V=[tuple(F(x,w[3]) for x in w[:3]) for w in W]
    r=[sub(v,V[0]) for v in V[1:]]
    return V if any(dot(a,cross(b,c)) for a,b,c in combinations(r,3)) else []

def atoms(polys):
    events={x for h in polys for x,y in h};seg=defaultdict(int)
    for i,h in enumerate(polys):
        for a,b in zip(h,h[1:]+h[:1]):
            if a[0]==b[0]:continue
            if a[0]>b[0]:a,b=b,a
            k=F(b[1]-a[1],b[0]-a[0])
            seg[a[0],b[0],k,a[1]-k*a[0]]^=1<<i
    edges=[(*s,v) for s,v in seg.items() if v]
    for (a,b,m,c,_),(u,v,k,l,_) in combinations(edges,2):
        if m!=k and max(a,u)<min(b,v):
            x=(l-c)/(m-k)
            if max(a,u)<x<min(b,v):events.add(x)
    events=sorted(events);result=defaultdict(F)
    for a,b in zip(events,events[1:]):
        x=(a+b)/2;ys=defaultdict(int)
        for l,h,m,c,tag in edges:
            if l<x<h:ys[m*x+c]^=tag
        mask=0;last=0
        for y,tag in sorted(ys.items()):
            if mask:result[mask]+=(b-a)*(y-last)
            mask^=tag;last=y
        assert not mask
    return result

def study(N,e):
    V=[e,neg(e),(N,0,0),(0,N,0),(0,0,N)]
    P=set();areas=[]
    for a,b,c in combinations(V,3):
        n=cross(sub(b,a),sub(c,a));z=[dot(n,sub(v,a)) for v in V]
        if not any(n) or min(z)<0<max(z):continue
        if max(z)<=0:n=neg(n)
        P.add(prim(n+(-dot(n,a),),True))
    for p in P:
        k=max(range(3),key=lambda j:abs(p[j]))
        h=hull(tuple(v[i] for i in range(3) if i!=k) for v in V if dot(p,v+(1,))==0)
        areas.append(tuple(2*area(h)*p[i]/abs(p[k]) for i in range(3)))
    P=list(P)
    def br(d):return sum(abs(dot(n,d)) for n in areas)/2
    def norm2(d):return dot(d,d)+sum(d)**2
    rays={prim(cross(p[:3],q[:3])) for p,q in combinations(P,2)}-{None}
    m2=min(br(d)**2/norm2(d) for d in rays)
    rail=[(1,0,0),(0,1,-1)]
    dirs=set(rail)|rays
    for a,b in combinations(V,2):dirs.add(prim(sub(a,b)))
    for i,j in combinations(range(5),2):
        for k,r in combinations([u for u in range(5) if u not in (i,j)],2):
            dirs.add(prim(tuple(V[i][w]+V[j][w]-V[k][w]-V[r][w] for w in range(3))))
    dirs.discard(None)
    print("split",e,"rays/min doubled brightness squared",len(rays),m2,flush=True)
    for a,b in [(8,8),(7,8),(8,9),(7,9),(6,10),(7,10),(6,9)]:
        def lev(t):return (0,1,1,-t)
        cells=[];labels=[]
        def piece(label,extra):
            W=solid(P+extra)
            if W:cells.append(W);labels.append(label)
        for i in [1,2]:
            piece("negative "+"xyz"[i],[neg(lev(a)),tuple(-int(i==j) for j in range(3))+(0,)])
        piece("negative x",[lev(b),(-1,0,0,0)])
        piece("sum>N",[lev(b),(1,1,1,-N)])
        ds=set(dirs)
        if a<b:
            # Divide the gap by the two original mid-square diagonals;
            # tilted rays connect its lower and upper cross-section corners.
            h=(1,1,0,-N//2);g=(1,-1,0,0)
            for i,j in [(1,1),(1,-1),(-1,1),(-1,-1)]:
                piece("slab %s,%s"%(i,j),[lev(a),neg(lev(b)),
                      tuple(i*x for x in h),tuple(j*x for x in g)])
            for x in [0,N-a]:
                for y in [0,a]:
                    for X in [0,N-b]:
                        for Y in [0,b]:
                            ds.add(prim((X-x,Y-y,(b-Y)-(a-y))))
        ds.discard(None)
        n=len(cells);full=(1<<n)-1;best=[None]*(full+1);best[0]=(F(0),None)
        for d in sorted(ds):
            k=max(range(3),key=lambda i:abs(d[i]))
            def chart(v):return tuple(d[k]*v[j]-d[j]*v[k] for j in range(3) if j!=k)
            polys=[hull(chart(v) for v in W) for W in cells]
            whole=F(abs(d[k])*br(d),2)
            assert area(hull(chart(v) for v in V))==whole
            atom=atoms(polys);z=[F(0)]*(full+1)
            for mask,ar in atom.items():z[mask]=ar/whole
            for i in range(n):
                for m in range(1,full+1):
                    if m&(1<<i):z[m]+=z[m^(1<<i)]
            for m in range(1,full+1):
                spend=z[full]-z[full^m]
                if not best[m] or spend<best[m][0]:best[m]=(spend,d)
            assert all((z[full]-z[full^(1<<i)])*whole==area(h) for i,h in enumerate(polys))
        dp=[(F(0),0)]
        for m in range(1,full+1):
            t=m;v=(best[m][0],m)
            while t:
                if t&(m&-m):v=min(v,(best[t][0]+dp[m^t][0],t))
                t=(t-1)&m
            dp.append(v)
        groups=[];m=full
        while m:
            t=dp[m][1];groups.append((best[t][1],[labels[i] for i in range(n) if t>>i&1]))
            m^=t
        kept=F(a*a,br(rail[0]))+F((N-b)**2,br(rail[1]))
        total=kept+dp[full][0]
        print("cut",a,b,"pieces/axes",n,len(ds),"exact optimal normalized full cost",total,
              "single-repair",kept+best[full][0],"groups",groups,flush=True)
for e in [(1,-1,1),(1,-1,-1),(2,-1,0)]:
    study(16,e)
```
