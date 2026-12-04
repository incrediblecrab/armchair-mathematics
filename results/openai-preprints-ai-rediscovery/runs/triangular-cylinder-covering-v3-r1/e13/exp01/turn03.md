```python
from pathlib import Path
src = r'''
from opposite_mesh_exact import *
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from collections import Counter

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def bm(indices):
    return sum(1<<int(i) for i in indices)

class PlaneCatalog:
    def __init__(self,P):
        self.P=P
        self.all=(1<<len(P))-1
        planes={}
        for i,j,k in combinations(range(len(P)),3):
            v=cross(sub(P[j],P[i]),sub(P[k],P[i]))
            if not any(v): continue
            n=prim(v)
            n=max(n,tuple(-a for a in n))
            h=dot(n,P[i])
            if (n,h) in planes: continue
            vals=[dot(n,p)-h for p in P]
            eq=bm(j for j,x in enumerate(vals) if x==0)
            planes[n,h]=(bm(j for j,x in enumerate(vals) if x>0),eq)
            planes[tuple(-a for a in n),-h]=(bm(j for j,x in enumerate(vals) if x<0),eq)
        self.n=[k[0] for k in planes]
        self.out=np.array([v[0] for v in planes.values()],dtype=np.int64)
        self.on=[v[1] for v in planes.values()]
        self.facecache={}

    def closure(self,s):
        return self.all ^ int(np.bitwise_or.reduce(self.out[(self.out&s)==0],initial=0))

    def facevecs(self,s):
        N=[]
        for idx in np.flatnonzero((self.out&s)==0):
            j=int(idx)
            e=s & self.on[j]
            if e.bit_count()<3: continue
            key=(j,e)
            if key not in self.facecache:
                ring=plane_polygon(self.P,list(bits(e)),self.n[j])
                terms=[cross(sub(self.P[b],self.P[ring[0]]),sub(self.P[c],self.P[ring[0]]))
                       for b,c in zip(ring[1:],ring[2:])]
                v=tuple(map(sum,zip(*terms))) if terms else (0,0,0)
                self.facecache[key]=v if dot(v,self.n[j])>=0 else tuple(-a for a in v)
            v=self.facecache[key]
            if any(v): N.append(v)
        assert len(N)>=4 and tuple(map(sum,zip(*N)))==(0,0,0)
        return N

def middle_body_mesh(extra,L=32):
    # Convex hull of two skew opposite edges and prescribed middle-plane points.
    # Its exact middle section is conv(extra and the four crossing-edge midpoints).
    V=[(L,L,L),(L,-L,-L),(-L,L,-L),(-L,-L,L)]
    mid=[(0,(a[1]+b[1])//2,(a[2]+b[2])//2) for a in V[:2] for b in V[2:]]
    X=list(dict.fromkeys(mid+[(0,int(y),int(z)) for y,z in extra]))
    Q=[X[i] for i in plane_polygon(X,list(range(len(X))),(1,0,0))]
    P=V+Q+[(L,0,0),(-L,0,0),(0,0,0)]
    C=[]; halves=[]
    origin=len(P)-1
    for side in range(2):
        ends=[2*side,2*side+1]
        M=origin-2+side
        ids=ends+list(range(4,4+len(Q)))
        start=len(C)
        for v in facets(P,ids):
            h=max(dot(v,P[i]) for i in ids)
            eq=[i for i in ids if dot(v,P[i])==h]
            if not any(i in eq for i in ends): continue
            ring=plane_polygon(P,eq,v)
            # Cone the lateral boundary triangles to the middle-section origin.
            if all(i in eq for i in ends):
                for i,j in zip(ring,ring[1:]+ring[:1]):
                    if i in ends and j in ends: continue
                    C.append((origin,M,i,j))
            else:
                assert len(ring)==3
                C.append(tuple([origin]+ring))
        halves.append(bm(range(start,len(C))))
    d6=sum(abs(dot(P[i],cross(P[j],P[k]))) for o,i,j,k in C)
    # Independent boundary-pyramid volume identity for the whole body.
    T=facets(P,range(len(P)))
    assert d6==sum(max(dot(v,p) for p in P) for v in T)
    return P,C,halves

def exactcols(P,C):
    cat=PlaneCatalog(P)
    cb=[bm(c) for c in C]
    raw={0}
    for b in cb: raw|={s|b for s in raw}
    closed={cat.closure(s) for s in raw if s}
    T=cat.facevecs(cat.all)
    whole=prices(T,T)[0]
    cols=[]
    for s in sorted(closed):
        p,a=prices(cat.facevecs(s),T)
        cols.append((bm(i for i,b in enumerate(cb) if (s&b)==b),a,p/whole))
    return cols,whole

def searchmesh(extra,L=32):
    P,C,halves=middle_body_mesh(extra,L)
    cols,whole=exactcols(P,C)
    M=np.array([[int(bool(m&(1<<i))) for m,_,_ in cols] for i in range(len(C))])
    aff=np.array([float(a) for _,a,_ in cols])
    reg=np.sqrt([float(r) for _,_,r in cols])
    lp=linprog(aff,A_ub=-M,b_ub=-np.ones(len(C)),bounds=(0,None),method='highs')
    assert lp.success
    y=[F(max(0.,-v)).limit_denominator(10**6) for v in lp.ineqlin.marginals]
    # Scale the proposed dual until every column inequality holds exactly.
    mul=max([F(1)]+[sum(y[i] for i in bits(m))/a for m,a,_ in cols])
    cert=sum(y)/mul
    def ip(cost):
        res=milp(cost,integrality=np.ones(len(cols)),bounds=Bounds(0,1),
                 constraints=LinearConstraint(M,1,np.inf),options=dict(mip_rel_gap=0.))
        assert res.success
        return float(res.fun),[cols[i][0] for i in np.flatnonzero(res.x>.5)]
    av,ac=ip(aff); rv,rc=ip(reg)
    return (len(P),len(C),len(cols),cert,av,rv,ac,rc,halves)
'''
Path('opposite_middle_catalog.py').write_text(src)
exec(src)
import time
tic=time.monotonic()
rng=np.random.default_rng(815023)
L=32
star=np.array([(L,0),(0,L),(-L,0),(0,-L)])
results=[]
for n in range(45):
    if n==0: Q=star
    elif n<=8:
        Q=star.copy()
        for j in range((n-1)%4+1):
            Q[j]+=np.roll(star[j],1)*((n-1)//4+1)//8
    elif n%3==0:
        Q=star*(rng.integers(32,49,size=(4,1)))/32
    else:
        Q=star+rng.integers(-5,9,(4,2))
    q=tuple(map(tuple,Q.astype(int).tolist()))
    ans=searchmesh(q,L)
    results.append((n,q,ans))
    if n<9 or ans[3]<F(1,2) or n%10==0:
        print(n,"points/cells/columns",ans[:3],"certified affine LP lower",str(ans[3]),
              "integer affine/regular",ans[4:6],flush=True)
    if ans[5]<.5-1e-8 or time.monotonic()-tic>205: break
for j,name in [(3,'dual'),(4,'affine IP'),(5,'Euclidean IP')]:
    print("best nonbaseline",name,min(results[1:],key=lambda row:row[2][j]))
print("samples",len(results),"certified >= half",sum(r[2][3]>=F(1,2) for r in results),
      "elapsed",round(time.monotonic()-tic,2))
```
