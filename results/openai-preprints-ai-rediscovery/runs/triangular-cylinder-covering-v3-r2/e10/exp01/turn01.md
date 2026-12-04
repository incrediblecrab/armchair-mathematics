```python
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

O = (F(0), F(0))
X = (F(1), F(0))
Y = (F(0), F(1))

def plus(p,q):
    return tuple(a+b for a,b in zip(p,q))
def minus(p,q):
    return tuple(a-b for a,b in zip(p,q))
def times(s,p):
    return tuple(s*a for a in p)
def cross(p,q):
    a,b,c=p; x,y,z=q
    return (b*z-c*y,c*x-a*z,a*y-b*x)
def dot(p,q):
    return sum(a*b for a,b in zip(p,q))
def hull_data(g,h):
    q=[(*v,F(0)) for v in (O,X,Y)]
    return [cross(minus(q[(i+1)%3],q[i]),minus((*g,t),q[i]))
            for i in range(3) for t in (h,h-1)]
def shadow(normals,d):
    return sum(abs(dot(n,d)) for n in normals)/4

# Strip off three lower barycentric bands whose widths are in the
# proportions (L_x,L_y,1-L_x-L_y).  Branches can use different bands.
def profile(g,h,Lp,Lm,rp,rm):
    pieces=[]; strip=[F(0)]*3
    for H,L,r in [(h,Lp,rp),(h-1,Lm,rm)]:
        def row(s):
            scale=min(1-s,r)
            xy=plus(times(s,g),times(1-s-scale,L))
            return (s*H,*xy,scale)
        for s,t in [(F(0),1-r),(1-r,F(1))]:
            if s<t: pieces.append((row(s),row(t)))
        for j,w in enumerate((*L,1-sum(L))):
            strip[j]+=abs(H)*(1-r)**2*w/2
    return pieces,strip

def proj_frame(v,w):
    i=max(range(2),key=lambda j:abs(v[j]-w[j]))
    k=1-i
    m=(v[k]-w[k])/(v[i]-w[i])
    return lambda x,t: (x[k]-m*x[i]-(v[k]-m*v[i])*t,
                        x[i]-v[i]*t,x[i]-w[i]*t)

def primitive(p):
    d=gcd(gcd(abs(p[0]),abs(p[1])),abs(p[2]))
    if not d: return None
    v=tuple(i//d for i in p)
    return v if next(i for i in v if i)!=-abs(next(i for i in v if i)) else tuple(-i for i in v)

E=[(1,0,0),(0,1,0),(0,0,1)]
def hits(pieces,v,w,n):
    obs=proj_frame(v,w)
    chunks=[]
    for rows in pieces:
        vs=[times(n,obs(plus((x,y),times(r,p)),t))
            for t,x,y,r in rows for p in (O,X,Y)]
        D=lcm(*(c.denominator for p in vs for c in p))
        V=[tuple(int(D*c) for c in p) for p in vs]
        # Faces of the difference polytope (cell lower corner = point - cube).
        tri=V[:3] if V[0]!=V[1] else V[3:]
        sides=[minus(tri[(i+1)%3],tri[i]) for i in range(3)]
        rails=[minus(V[i+3],V[i]) for i in range(3)]
        raw=E+[cross(sides[0],sides[1])]+[cross(sides[i],rails[i]) for i in range(3)]
        raw += [cross(e,b) for e in sides+rails for b in E]
        nor=set(primitive(z) for z in raw)-{None}
        lo=[min(p[i] for p in V)//D for i in range(3)]
        hi=[-((-max(p[i] for p in V))//D) for i in range(3)]
        shape=tuple(b-a for a,b in zip(lo,hi))
        if min(shape)<=0: continue
        coords=np.ogrid[tuple(slice(a,b) for a,b in zip(lo,hi))]
        good=np.ones(shape,dtype=bool)
        for z in nor:
            lb=min(dot(z,p) for p in V)-D*sum(max(i,0) for i in z)
            ub=max(dot(z,p) for p in V)-D*sum(min(i,0) for i in z)
            assert D*sum(abs(i)*max(abs(a),abs(b)) for i,a,b in zip(z,lo,hi)) < 2**62
            field=sum((D*i)*arr for i,arr in zip(z,coords) if i)
            good &= (lb<field)&(field<ub)
        chunks.append(np.stack(np.nonzero(good),axis=1)+np.array(lo))
    return np.unique(np.concatenate(chunks),axis=0)

def cut(H,ca,cb):
    # Integer costs per tile. The infinity arcs cost more than buying one whole side.
    L,il=np.unique(H[:,[0,1]],axis=0,return_inverse=True)
    R,ir=np.unique(H[:,[0,2]],axis=0,return_inverse=True)
    nl,nr=len(L),len(R); s=nl+nr; t=s+1
    assert min(ca*nl,cb*nr)+1<2**31
    row=np.r_[np.full(nl,s),il,nl+np.arange(nr)]
    col=np.r_[np.arange(nl),nl+ir,np.full(nr,t)]
    weight=np.r_[np.full(nl,ca),np.full(len(il),min(ca*nl,cb*nr)+1),np.full(nr,cb)]
    graph=coo_matrix((weight,(row,col)),shape=(t+1,t+1)).tocsr()
    return int(maximum_flow(graph,s,t).flow_value)

def normalized(g,h,Lp,Lm,rp,rm,v,w,n):
    pieces,strip=profile(g,h,Lp,Lm,rp,rm)
    H=hits(pieces,v,w,n)
    ns=hull_data(g,h)
    f=shadow(ns,(*v,F(1))); j=shadow(ns,(*w,F(1)))
    ca,cb=1/f,1/j
    D=lcm(ca.denominator,cb.denominator)
    result=2*sum(strip)+F(cut(H,int(D*ca),int(D*cb)),D*n*n)
    return result,len(H),(f,j)

half=F(1,2)
for g,Lp,Lm in [(O,X,X),((F(1,8),F(1,8)),X,X),
                ((F(1,8),F(1,8)),X,Y)]:
    v=times(2,minus(g,Lp)); w=times(-2,minus(g,Lm))
    for n in (16,32,64):
        val,edges,sh=normalized(g,half,Lp,Lm,half,half,v,w,n)
        print("g/bands",g,Lp,Lm,"n",n,"edges",edges,"shadows",sh,"minimum fraction",val)
```
