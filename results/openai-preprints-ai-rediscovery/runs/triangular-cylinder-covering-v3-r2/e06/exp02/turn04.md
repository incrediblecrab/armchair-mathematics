```python
from fractions import Fraction as F
from itertools import product, combinations
from functools import reduce
from math import gcd, sqrt

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    x,y,z=a; X,Y,Z=b
    return (y*Z-z*Y,z*X-x*Z,x*Y-y*X)
def prim(v):
    g=reduce(gcd,v,0)
    return tuple(x//g for x in v) if g else tuple(v)
def hull2(S):
    pts=sorted(set(S))
    def half(L):
        H=[]
        for z in L:
            while len(H)>=2:
                p,q=H[-2:]
                if (q[0]-p[0])*(z[1]-p[1])>(q[1]-p[1])*(z[0]-p[0]):
                    break
                H.pop()
            H.append(z)
        return H
    return half(pts)[:-1]+half(pts[::-1])[:-1]
def area2(H):
    return abs(sum(p[0]*q[1]-p[1]*q[0] for p,q in zip(H,H[1:]+H[:1])))/2

def separate(G,V):
    # lambda is homogeneous; admissible cone is defined by rows >= 0.
    rows=[(1,0,0),(0,1,0),(0,0,1)]
    rows += [tuple(-dot(g,v) for g in G) for v in V]
    best=None
    for a,b in combinations(rows,2):
        l=cross(a,b)
        if sum(l)<0: l=tuple(-x for x in l)
        if sum(l)==0 or any(dot(l,h)<0 for h in rows): continue
        H=prim(tuple(dot(l,c) for c in zip(*G)))
        if not any(H[:3]):
            assert H[3]<=0
            return ()
        # Sorting heuristic only. All feasibility tests use integers.
        key=(-sum(dot(H,v) for v in V)/sqrt(dot(H[:3],H[:3])),H)
        if best is None or key>best[0]: best=key,H
    assert best is not None
    return best[1]

def certify(G,V):
    H=sorted(set(separate(T,V) for T in product(*G))-{()})
    assert all(dot(h,v)<=0 for h in H for v in V)
    # Exact homogeneous vertices of intersection
    W=set()
    for a,b,c in combinations(H,3):
        U,VV,Z=cross(b,c) if len(b)==3 else cross(b[:3],c[:3]),cross(c[:3],a[:3]),cross(a[:3],b[:3])
        d=dot(a[:3],U)
        if not d: continue
        w=prim(tuple(-a[3]*i-b[3]*j-c[3]*k for i,j,k in zip(U,VV,Z))+(d,))
        if w[3]<0: w=tuple(-x for x in w)
        if all(dot(h,w)<=0 for h in H): W.add(w)
    faces=[]
    for h in H:
        k=next(i for i in range(3) if h[i])
        i,j=(k+1)%3,(k+2)%3
        P=hull2([(F(w[i],w[3]),F(w[j],w[3])) for w in W if dot(h,w)==0])
        if len(P)<3: continue
        s=area2(P)/abs(h[k])
        faces.append((h[:3],tuple(s*v for v in h[:3])))
    assert len(faces)>=4 and all(sum(f[1][k] for f in faces)==0 for k in range(3))
    vals=[]
    for (n,_),(m,_) in combinations(faces,2):
        u=prim(cross(n,m))
        if not any(u): continue
        twoB=sum(abs(dot(u,f)) for _,f in faces)
        vals.append((twoB**2/(4*dot(u,u)),u))
    return len(W),len(faces),min(vals)

def trial(N,h,u,ep,eq):
    # Coordinates are N times those of the sharp seed.
    p,q,r=u
    a=N//2-h
    V=[(-N,0,0,1),(N,0,0,1),(0,-N,N,1),(0,N,N,1)]
    G1=[(0,1,-1,0),(0,-1,-1,0),(0,0,1,-a)]
    G2=[(1,0,1,-N),(-1,0,1,-N),(0,0,-1,N-a)]
    gap=[(i*(N-t),j*t,t) for t in (a,N-a) for i,j in product((-1,1),repeat=2)]
    P=tuple(ep*x for x in (q,-p,0))
    Q=tuple(eq*x for x in (r,0,-p))
    lo=min(dot(P,z) for z in gap); bo=min(dot(Q,z) for z in gap)
    w=max(dot(P,z) for z in gap)-lo; v=max(dot(Q,z) for z in gap)-bo
    R=tuple(v*x+w*y for x,y in zip(P,Q))
    M=max(dot(R,z) for z in gap)
    G3=[tuple(-x for x in P)+(lo,),tuple(-x for x in Q)+(bo,),prim(R+(-M,))]
    # Third triangle in (P,Q) coordinates has intercepts D/v,D/w.
    # Its physical area is Ccoeff/sqrt(u.u), in original coordinates.
    D=M-v*lo-w*bo
    Ccoeff=F(D*D,2*w*v*abs(p)*N*N)
    twobase=F(2*a*a,N*N)
    nw,nf,(s,axis)=certify([G1,G2,G3],V)
    s/=N**4
    ratio=(float(twobase)+float(Ccoeff)/sqrt(dot(u,u)))/sqrt(float(s))
    return (ratio,N,h,u,ep,eq,nw,nf,twobase,Ccoeff,s,axis)
out=[trial(N,1,u,ep,eq) for N in (16,64) for u in
     [(1,2,3),(1,2,1),(4,8,1),(16,32,1),(32,64,1)]
     for ep,eq in product((-1,1),repeat=2)]
print("count",len(out),"minimum ratio",min(out))
print("greatest min-shadow squared",max(out,key=lambda a:a[-2]))
print("counts (vertices, facets)",sorted(set((a[6],a[7]) for a in out)))
for N in (16,64):
    for u in [(1,2,3),(1,2,1),(4,8,1),(16,32,1),(32,64,1)]:
        print(min(a for a in out if a[1]==N and a[3]==u))
```
