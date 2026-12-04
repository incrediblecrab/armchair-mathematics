```python
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from functools import reduce
from math import gcd, floor
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(p):
    g=reduce(gcd,p,0)
    if not g:return None
    if next(x for x in p if x)<0:g=-g
    return tuple(x//g for x in p)
def hull(ps):
    ps=sorted(set(ps))
    def half(it):
        h=[]
        for c in it:
            while len(h)>1:
                a,b=h[-2:]
                if (b[0]-a[0])*(c[1]-a[1])>(b[1]-a[1])*(c[0]-a[0]):break
                h.pop()
            h.append(c)
        return h
    return half(ps)[:-1]+half(reversed(ps))[:-1]
def area2(h):
    return abs(sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(h,h[1:]+h[:1])))
def clip(poly,p):
    val=[p[0]*x+p[1]*y+p[2] for x,y in poly]
    if min(val)>=0:return [],poly
    if max(val)<=0:return poly,[]
    lo=[];hi=[]
    for i,(b,v) in enumerate(zip(poly,val)):
        a=poly[i-1];u=val[i-1]
        if u*v<0:
            s=u/(u-v);t=(a[0]+s*(b[0]-a[0]),a[1]+s*(b[1]-a[1]))
            lo.append(t);hi.append(t)
        if v<=0:lo.append(b)
        if v>=0:hi.append(b)
    return lo,hi

def experiment(E,n=2):
    V=[(0,0,0),(8,0,0),(0,8,0),(0,0,8),E]
    edges=[(a,b,prim(sub(b,a))) for a,b in combinations(V,2)]
    dirs=list(dict.fromkeys(d for a,b,d in edges))
    ne=len(dirs)
    for T in (V[:4],[E,*V[1:4]]):
        for i in [1,2,3]:
            oth=[j for j in [1,2,3] if j!=i]
            d=prim(tuple(T[0][j]+T[i][j]-T[oth[0]][j]-T[oth[1]][j] for j in range(3)))
            if d not in dirs:dirs.append(d)
    # Project actual subdivided tetrahedron edges, not just its facet-parallel cuts.
    # Their translates include edges of both old sharp half-sections, and cuts
    # transverse to the small tetrahedron between the two split endpoints.
    shifts=[tuple(sum(v[j] for v in S) for j in range(3))
            for S in combinations_with_replacement(V,n-1)]
    planes=set();costs=[];lookups=[];cuts=[];sizes=[]
    for d in dirs:
        k=max(range(3),key=lambda j:abs(d[j]));i,j=[u for u in range(3) if u!=k]
        poly=hull((F(v[i]*d[k]-v[k]*d[i],d[k]),F(v[j]*d[k]-v[k]*d[j],d[k])) for v in V)
        whole=area2(poly)
        pp=set()
        for a,b,e in edges:
            normal=cross(e,d)
            if not any(normal):continue
            for off in shifts:
                p=prim(tuple(n*z for z in normal)+(-dot(normal,tuple(x+y for x,y in zip(a,off))),))
                s=[dot(p[:3],v)+p[3] for v in V]
                if min(s)<0<max(s):pp.add(p)
        pp=sorted(pp);planes.update(pp)
        cells={0:poly}
        for t,p in enumerate(pp):
            new={}
            for key,poly in cells.items():
                lo,hi=clip(poly,(p[i],p[j],p[3]))
                if lo:new[key]=lo
                if hi:new[key|1<<t]=hi
            cells=new
        lookup={}
        start=len(costs)
        for key,poly in cells.items():
            f=area2(poly)/whole
            assert f>0
            lookup[key]=len(costs);costs.append(f)
        assert sum(costs[start:])==1
        lookups.append(lookup);cuts.append(pp);sizes.append(len(costs))
    planes=sorted(planes);pid={p:j for j,p in enumerate(planes)}
    # Every dual row below has an actual rational point in K, independent of
    # whether the sampled rows include every physical chamber.
    rng=np.random.default_rng(411)
    den=65521
    samples=[]
    for T in combinations(V,4):
        a,b,c,d=T
        if not dot(sub(b,a),cross(sub(c,a),sub(d,a))):continue
        cuts1=np.sort(rng.integers(1,den,size=(6500,3)),axis=1)
        w=np.diff(np.pad(cuts1,((0,0),(1,1)),constant_values=(0,den)),axis=1)
        samples.append(w@np.asarray(T,dtype=np.int64))
    pts=np.vstack(samples)
    mat=np.array(planes,dtype=np.int64)
    vals=pts@mat[:,:3].T+den*mat[:,3]
    vals=vals[np.all(vals!=0,axis=1)]>0
    cols=[]
    for pp,lookup in zip(cuts,lookups):
        idx=[pid[p] for p in pp]
        packed=np.packbits(vals[:,idx],axis=1,bitorder="little")
        cols.append(np.fromiter((lookup[int.from_bytes(row.tobytes(),"little")] for row in packed),
                                dtype=np.int32,count=len(packed)))
    print("split",E,"subdivision",n,"planes/cells",len(planes),len(costs),flush=True)
    for nd in sorted(set([ne,len(dirs)])):
        R=np.unique(np.array(cols[:nd]).T,axis=0)
        rng.shuffle(R,axis=0)
        nc=sizes[nd-1];cf=np.array([float(c) for c in costs[:nc]])
        M=csr_matrix((np.ones(R.size),R.ravel(),np.arange(0,R.size+1,nd)),shape=(len(R),nc))
        active=np.arange(min(1500,len(R)))
        for it in range(18):
            A=M[active]
            lp=linprog(cf,A_ub=-A,b_ub=-np.ones(len(active)),bounds=(0,None),method="highs")
            assert lp.success
            q=10**9
            y=np.array([max(0,floor(-v*q)) for v in lp.ineqlin.marginals],dtype=np.int64)
            used=A.astype(np.int64).T@y
            sc=max([F(q)]+[F(int(u))/f for u,f in zip(used,costs[:nc]) if u])
            lb=F(int(y.sum()))/sc
            gap=1-M@lp.x
            bad=np.flatnonzero(gap>1e-8)
            if lb>F(1,2) or not len(bad):break
            more=bad[np.argsort(-gap[bad],kind="stable")[:700]]
            active=np.union1d(active,more)
        print(" directions/cells/observed chambers/dual support",nd,nc,len(R),np.count_nonzero(y),
              "exact normalized lower",lb,float(lb),flush=True)
        if lb<=F(1,2):
            fit=milp(cf,integrality=np.ones(nc),bounds=Bounds(0,1),
                     constraints=LinearConstraint(M,1,np.inf),
                     options={"time_limit":22,"mip_rel_gap":0})
            if fit.x is not None:
                S=np.flatnonzero(fit.x>.5)
                assert np.all(np.asarray(M[:,S].sum(axis=1)).ravel()>=1)
                print(" sampled integer candidate",sum(costs[j] for j in S),
                      "solver lower",fit.mip_dual_bound,"used axes",
                      [(d,sum(costs[j] for j in S if l<=j<h))
                       for d,l,h in zip(dirs,[0]+sizes,sizes) if any(l<=j<h for j in S)],flush=True)

for E in [(0,1,-1),(-1,1,1),(-2,1,1),(0,1,-2)]:
    experiment(E)
```
