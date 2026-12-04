```python
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, sqrt
from collections import defaultdict
from time import monotonic
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

# Directional pricing oracle for finer meshes. Charge the projected UNION of
# assigned cells, never the sum over their separate projections. A strict hit
# would give convex clusters after cutting along the lifted shadow-atom edges.
def comp(n,k=4):
    if k==1:
        if n>=0: yield (n,)
    else:
        for i in range(n+1):
            for tail in comp(n-i,k-1): yield (i,*tail)

def mesh(n):
    P=[]; idx={}; C=[]
    def add(p):
        p=tuple(p)
        if p not in idx: idx[p]=len(P); P.append(p)
        return idx[p]
    for k in (1,2,3):
        for b in comp(n-k):
            pairs=list(combinations(range(4),k))
            vs=[add([2*(b[i]+(i in s)) for i in range(4)]) for s in pairs]
            if k!=2:
                C.append(vs); continue
            # x=b+w, 0<=w_i<=1, sum w_i=2 is an octahedron. Center-to-facet
            # subdivision respects all middle planes b_i+b_j+w_i+w_j=n/2.
            if not any(2*(b[i]+b[j]+1)==n for i,j in pairs):
                C.append(vs); continue
            cent=add([2*x+1 for x in b])
            for i in range(4):
                for flag in (True,False):
                    C.append([cent]+[v for s,v in zip(pairs,vs) if (i in s)==flag])
    return np.array(P,dtype=int),C

def hull(points):
    order=sorted(set(points))
    def chain(pts):
        st=[]
        for x,y in pts:
            while len(st)>=2:
                a,b=st[-2]; c,d=st[-1]
                if (c-a)*(y-b)>(d-b)*(x-a): break
                st.pop()
            st.append((x,y))
        return st[:-1]
    return chain(order)+chain(reversed(order))

def atoms(P,C,d):
    k=max(range(3),key=lambda j:abs(d[j]))
    js=[j for j in range(3) if j!=k]
    Q=[tuple(d[k]*int(p[j])-d[j]*int(p[k]) for j in js) for p in P]
    H=[hull(Q[i] for i in c) for c in C]
    # Every active nonvertical edge has ordinate (a*x+b)/c.
    L=[]; li={}; segments=[]; xevents=set()
    for i,poly in enumerate(H):
        ids=[]
        for (x,y),(X,Y) in zip(poly,poly[1:]+poly[:1]):
            xevents.add(F(x))
            if x==X: continue
            a,b,c=Y-y,X*y-x*Y,X-x
            g=gcd(a,b,c)*(1 if c>0 else -1)
            key=a//g,b//g,c//g
            if key not in li: li[key]=len(L); L.append(key)
            ids.append((min(x,X),max(x,X),li[key]))
        segments.append(ids)
    # Subdividing by extraneous line intersections is harmless.
    xmin,xmax=min(xevents),max(xevents)
    for (a,b,c),(A,B,C0) in combinations(L,2):
        den=a*C0-A*c
        if den:
            t=F(B*c-b*C0,den)
            if xmin<t<xmax: xevents.add(t)
    xs=sorted(xevents); prices=defaultdict(F)
    for lo,hi in zip(xs,xs[1:]):
        x=(lo+hi)/2
        y=[(a*x+b)/c for a,b,c in L]
        toggles=defaultdict(int)
        for i,edges in enumerate(segments):
            z=[y[j] for m,M,j in edges if m<x<M]
            if z:
                assert len(z)==2 and z[0]!=z[1]
                for h in z: toggles[h]^=1<<i
        events=sorted(toggles); active=0
        for a,b in zip(events,events[1:]):
            active^=toggles[a]
            if active: prices[active]+=(hi-lo)*(b-a)
        if events: assert active==toggles[events[-1]]
    # Assert partition area matches independent shoelace for the whole body.
    T=hull(Q)
    area=F(abs(sum(x*Y-X*y for (x,y),(X,Y) in zip(T,T[1:]+T[:1]))),2)
    assert sum(prices.values())==area
    return [(s,v/area) for s,v in prices.items()]

def bits(s):
    while s:
        b=s&-s; yield b.bit_length()-1; s-=b

def canonical(d):
    return max(d,tuple(-v for v in d))

def orbit(v): return sorted({canonical(d) for d in permutations(v)})

def model(C,dirs,As):
    n=len(C); nd=len(dirs); rows=[]; cols=[]; vals=[]; rhs=[]
    aff=[F(0)]*(n*nd); reg=[0.]*(n*nd)
    for i in range(n):
        for j in range(nd):
            rows.append(i); cols.append(j*n+i); vals.append(-1)
        rhs.append(-1)
    for j,d in enumerate(dirs):
        bright=sum(map(abs,d))/sqrt(2*sum(v*v for v in d))
        for s,c in As[d]:
            col=len(aff); aff.append(c); reg.append(float(c)*bright)
            for i in bits(s):
                row=len(rhs)
                rows.extend((row,row)); cols.extend((n*j+i,col)); vals.extend((1,-1))
                rhs.append(0)
    A=coo_matrix((vals,(rows,cols)),shape=(len(rhs),len(aff))).tocsc()
    return aff,np.array(reg),A,np.array(rhs)

def cert_dual(lp,aff,A,rhs):
    # For 0<=variables<=1, each violated dual constraint costs at most its
    # positive excess. Use exactly the returned nonpositive row prices rounded
    # toward zero to a common denominator; sparse multiply in int64.
    den=10**9
    y=np.minimum(0,np.trunc(den*lp.ineqlin.marginals)).astype(np.int64)
    assert np.abs(y).max()*max(A.shape)<2**62
    at=A.T @ y
    violation=sum((max(F(0),F(int(a),den)-c) for a,c in zip(at,aff)),F(0))
    return F(int(rhs @ y),den)-violation

t0=monotonic()
for n in (2,4,6):
    P,C=mesh(n)
    print("lattice",n,"points/cells",len(P),len(C),flush=True)
    As={}; dirs=[]
    for group in ((1,-1,0,0),(1,1,-1,-1),(2,-1,-1,0),(2,-2,1,-1)):
        ds=orbit(group)
        for d in ds: As[d]=atoms(P,C,d)
        dirs.extend(ds)
        af,rg,A,rhs=model(C,dirs,As)
        lp=linprog(list(map(float,af)),A_ub=A,b_ub=rhs,bounds=(0,1),method='highs',
                   options=dict(time_limit=24))
        if not lp.success:
            print("affine LP status",lp.status,flush=True); break
        lb=cert_dual(lp,af,A,rhs)
        msg=["directions",len(dirs),"atoms",sum(map(len,As.values())),
             "affine LP",round(lp.fun,10),"exact dual",str(lb)]
        if lp.fun<.5-1e-8:
            le=linprog(rg,A_ub=A,b_ub=rhs,bounds=(0,1),method='highs',
                       options=dict(time_limit=18))
            msg.extend(["Euclidean LP",round(le.fun,10) if le.success else le.status])
            if le.success and le.fun<.5-1e-8:
                # The assignment variables alone need to be integral.
                ig=np.zeros(len(rg)); ig[:len(C)*len(dirs)]=1
                ip=milp(rg,integrality=ig,bounds=Bounds(0,1),
                        constraints=LinearConstraint(A,-np.inf,rhs),
                        options=dict(time_limit=16,mip_rel_gap=0.))
                msg.extend(["Euclidean IP incumbent/bound",ip.fun,getattr(ip,"mip_dual_bound",None)])
                if ip.fun is not None and ip.fun<.5-1e-8:
                    X=ip.x[:len(C)*len(dirs)].reshape(len(dirs),len(C))
                    print("HIT assignment masks",[(d,sum(1<<int(i) for i in np.flatnonzero(row>.5)))
                          for d,row in zip(dirs,X) if max(row)>.5],flush=True)
        print(*msg,"elapsed",round(monotonic()-t0,1),flush=True)
        if monotonic()-t0>175: break
    if monotonic()-t0>175: break
```
