```python
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm
import networkx as nx

O, X, Y = (F(0),F(0)), (F(1),F(0)), (F(0),F(1))
Q = (O,X,Y)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def lerp(a,b,t): return tuple(x+t*(y-x) for x,y in zip(a,b))
def det(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
def shadow(g,h,v):
    return sum(abs(det((*sub(Q[(i+1)%3],Q[i]),0),(*sub(g,Q[i]),t),(*v,1)))
               for i in range(3) for t in (h,h-1))/4

def model(g,h,L,M,r,s,A,B):
    # A and B are the intersections with the base plane of the lines
    # through the upper and lower pole in the two prospective directions.
    v=tuple((a-b)/h for a,b in zip(g,A))
    w=tuple((a-b)/(1-h) for a,b in zip(B,g))
    i=max(range(2),key=lambda j:abs(v[j]-w[j]))
    if v[i]==w[i]: return None
    j=1-i
    m=(v[j]-w[j])/(v[i]-w[i])
    def obs(p,t):
        u=p[i]-v[i]*t
        return (p[j]-v[j]*t-m*u,u,p[i]-w[i]*t)
    parts=[]
    for H,P,R in [(h,L,r),(h-1,M,s)]:
        def tri(t):
            d=min(1-t,R)
            return [obs(tuple(t*a+(1-t-d)*b+d*c for a,b,c in zip(g,P,z)),t*H) for z in Q]
        for a,b in [(F(0),1-R),(1-R,F(1))]:
            if a<b: parts.append(tri(a)+tri(b))
    return parts,(1/shadow(g,h,v),1/shadow(g,h,w)),h*(1-r)**2+(1-h)*(1-s)**2

edges=((0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5))
def hull(P):
    S=sorted(set(P))
    def half(S):
        H=[]
        for c in S:
            while len(H)>=2:
                a,b=H[-2:]
                if (b[0]-a[0])*(c[1]-a[1])>(b[1]-a[1])*(c[0]-a[0]): break
                H.pop()
            H.append(c)
        return H
    return half(S)[:-1]+half(S[::-1])[:-1]

# A trace is stored by its values at both slab ends. Section vertices
# follow straight traces until q reaches a vertex of the 3D piece.
def sections(parts,lo,hi):
    R=[]
    for P in parts:
        pair={}
        for i,j in edges:
            a,b=P[i],P[j]
            if a[0]>b[0]: a,b=b,a
            if a[0]<=lo<hi<=b[0]:
                D=b[0]-a[0]
                z=tuple(lerp(a[1:],b[1:],(t-a[0])/D) for t in (lo,hi))
                pair[lerp(*z,F(1,2))]=z
        if pair:
            H=hull(pair)
            assert len(H)>=3
            R.append(tuple(pair[p] for p in H))
    return R

def breaks(R):
    S={F(0),F(1)}
    for j in (0,1):
        traces=set((a[j],b[j]) for P in R for a,b in P)
        for (a,b),(c,d) in combinations(traces,2):
            e,f=a-c,b-d
            if e*f<0: S.add(e/(e-f))
    return sorted(S)

def cuts(R,j,k):
    traces=sorted(set((a[j],b[j]) for P in R for a,b in P),key=sum)
    return [lerp(a,b,F(i,k)) for a,b in zip(traces,traces[1:]) for i in range(k)]+traces[-1:]

def project(z,p): return z[0]*p[0]+z[1]*p[1]
def constraints(P):
    # CCW slice edges have fixed normals within this slab; their
    # supporting values are affine functions of the slab parameter.
    C=[]
    for i,(a,b) in enumerate(P):
        c,d=P[(i+1)%len(P)]
        dx,dy=(c[0]+d[0]-a[0]-b[0],c[1]+d[1]-a[1]-b[1])
        z=(-dy,dx)
        C.append((z,(project(z,a),project(z,b))))
    for z in [(1,0),(-1,0),(0,1),(0,-1)]:
        C.append((z,tuple(min(project(z,p[j]) for p in P) for j in (0,1))))
    return C

def adjacent(C,u,U,v,V):
    # Strict separating-axis tests for positive-volume intersection.
    # Each inequality cuts an interval in the *same* slab parameter.
    lo,hi=F(0),F(1)
    for (x,y),(a,b) in C:
        p=U if x>=0 else u
        q=V if y>=0 else v
        f=x*p[0]+y*q[0]-a
        g=x*p[1]+y*q[1]-b
        if max(f,g)<=0: return False
        if f<=0: lo=max(lo,f/(f-g))
        if g<=0: hi=min(hi,f/(f-g))
        if lo>=hi: return False
    return True

def slab(R,dq,weights,k):
    U,V=(cuts(R,j,k) for j in (0,1))
    C=[constraints(P) for P in R]
    wu,wv=([dq*wt*(sum(b)-sum(a))/2 for a,b in zip(T,T[1:])]
           for T,wt in zip((U,V),weights))
    D=lcm(*(x.denominator for x in wu+wv))
    aa,bb=([int(x*D) for x in L] for L in (wu,wv))
    inf=min(sum(aa),sum(bb))+1
    G=nx.DiGraph()
    for i,c in enumerate(aa): G.add_edge("s",i,capacity=c)
    for j,c in enumerate(bb): G.add_edge(~j,"t",capacity=c)
    for i,(u,U1) in enumerate(zip(U,U[1:])):
        for j,(v,V1) in enumerate(zip(V,V[1:])):
            if any(adjacent(c,u,U1,v,V1) for c in C):
                G.add_edge(i,~j,capacity=inf)
    return F(nx.minimum_cut_value(G,"s","t"),D)

def cost(case,k=1):
    parts,weights,total=model(*case)
    knots=sorted(set(p[0] for P in parts for p in P))
    for lo,hi in zip(knots,knots[1:]):
        R=sections(parts,lo,hi)
        if not R: continue
        T=breaks(R)
        for a,b in zip(T,T[1:]):
            S=[tuple((lerp(x,y,a),lerp(x,y,b)) for x,y in P) for P in R]
            total+=slab(S,(hi-lo)*(b-a),weights,k)
    return total

# Unlike a uniform square mesh, this mesh includes all edges of both
# projected branch footprints. Buying one aligned footprint incurs
# zero staircase penalty, even at refinement k=1.
half=F(1,2)
Z=(F(1,2),F(1,2))
base=[
    (O,half,X,X,half,half,X,X),
    (O,half,X,Y,half,half,X,Y),
    (O,F(1,4),X,Z,half,half,X,Z),
]
for case in base:
    print("sharp-seed check:",cost(case),case,flush=True)

trials=[]
for h,(L,M),(r,s) in product(
        (F(1,4),half),
        ((X,X),(X,Y),(X,Z)),
        ((half,half),(F(3,8),F(5,8)))):
    for g in [(F(1,8),F(1,16)),(F(0),F(1,8))]:
        for alpha,beta in [(F(1),F(1)),(F(5,4),F(3,4))]:
            A=lerp(g,L,alpha); B=lerp(g,M,beta)
            case=(g,h,L,M,r,s,A,B)
            trials.append((cost(case),case))
trials.sort()
print("number of perturbed cases:",len(trials))
for value,case in trials[:6]:
    print("fraction",value,"refined",cost(case,2),"parameters",case,flush=True)
```
