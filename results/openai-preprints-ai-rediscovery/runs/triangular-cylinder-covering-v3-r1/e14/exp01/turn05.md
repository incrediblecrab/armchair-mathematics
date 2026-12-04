```python
import itertools as it, math, time, heapq
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Make all six edges available. This imposes the projection constraints
# associated to all three sharp opposite-edge matchings, not just one.
# Add orbits of surrounding obliques. Test whether the seven-point LP
# separates from singletons on exactly the same FULL tetrahedral mesh.
per=list(it.permutations(range(3)))
E=np.eye(3,dtype=int)
Vs=[np.array([(0,0,0),E[k],E[k]+E[j],(1,1,1)]) for i,j,k in per]
Ws=[[(-E[i],0),(E[i]-E[j],0),(E[j]-E[k],0),(E[k],1)] for i,j,k in per]
def canon(d):
    d=tuple(map(int,d))
    return d if next(t for t in d if t)>0 else tuple(-t for t in d)
def orbit(b):
    # Derivatives of the four barycentric coordinates, in vertex order
    # 000,001,011,111, are (-c,c-b,b-a,a).
    return sorted({canon((z,z+y,-w)) for w,x,y,z in it.permutations(b)})
edges=orbit((-1,1,0,0))
far=orbit((-5,1,1,3))
face=orbit((-3,2,1,0))
near=orbit((-3,3,1,-1))
def norm2(d):
    a,b,c=d
    return a*a+b*b+c*c-b*(a+c)
def stencil(d):
    k=next(i for i in range(3) if d[i])
    u,v=[i for i in range(3) if i!=k]
    ns=set()
    for e in it.product([0,1],repeat=3):
        n=tuple(map(int,np.cross(d,e)));g=math.gcd(*n)
        if g:
            if next(t for t in n if t)<0:g=-g
            ns.add(tuple(x//g for x in n))
    pts=set()
    def levels(n):return range(sum(min(x,0) for x in n),1+sum(max(x,0) for x in n))
    for n,m in it.combinations(sorted(ns),2):
        det=n[u]*m[v]-n[v]*m[u]
        if det:
            for a,b in it.product(levels(n),levels(m)):
                pts.add((Q(a*m[v]-b*n[v],det),Q(b*n[u]-a*m[u],det)))
    rays=set()
    for W in Ws:
        for n,b in W:
            if n@d==0:
                x,y=int(n[v]),-int(n[u]);g=math.gcd(x,y)
                rays.update([(x//g,y//g),(-x//g,-y//g)])
    rays=sorted(rays,key=lambda h:math.atan2(h[1],h[0]))
    tests=[(a+c,b+e) if (a+c,b+e)!=(0,0) else (-b,a)
           for (a,b),(c,e) in zip(rays,rays[1:]+rays[:1])] or [(0,0)]
    raw=[[] for p in per]
    for j,W in enumerate(Ws):
        for X,Y in sorted(pts):
            lo=[];hi=[];side=[]
            for n,b in W:
                f=b-int(n[u])*X-int(n[v])*Y;s=int(n@d)
                if s>0:hi.append(f/s)
                elif s<0:lo.append(f/s)
                elif f<0:break
                elif f==0:side.append(n)
            else:
                w=min(hi)-max(lo)
                if w>0:
                    for l,(a,b) in enumerate(tests):
                        if all(n[u]*a+n[v]*b<=0 for n in side):raw[j].append((X,Y,l,w))
    sc=math.lcm(d[k],*(z.denominator for s in raw for r in s for z in r[:2]))
    M=math.lcm(*(r[3].denominator for s in raw for r in s))
    st=[[(int(X*sc),int(Y*sc),l,int(w*M)) for X,Y,l,w in s] for s in raw]
    def key(t):return ((t[u]*d[k]-d[u]*t[k])*(sc//d[k]),
                       (t[v]*d[k]-d[v]*t[k])*(sc//d[k]))
    return st,key,M
from functools import lru_cache
stencil=lru_cache(None)(stencil)
F=np.array([(0,0,0),(1,0,0),(1,1,0),(2,1,0),(2,1,1),(0,1,1),(0,0,1)])
def placements(cell,N,gen):
    templates=set()
    for tri in it.permutations(gen,3):
        if not np.dot(tri[0],np.cross(tri[1],tri[2])):continue
        for sign in it.product([-1,1],repeat=3):
            V=(F*np.array(sign))@np.array(tri)
            templates.add(tuple(sorted(map(tuple,V-np.array(min(map(tuple,V)))))))
    grid=np.full((N,N,N,6),-1,dtype=np.int32)
    for i,(t,j) in enumerate(cell):grid[(*t,j)]=i
    base=np.array([t for t,j in cell]);typ=np.array([j for t,j in cell])
    out=[]
    for T in sorted(templates):
        T=np.array(T)
        mask=np.all((base+T.min(axis=0)>=0)&(base+T.max(axis=0)<N),axis=1)
        if mask.any():
            V=base[mask,None,:]+T[None,:,:]
            idx=grid[V[:,:,0],V[:,:,1],V[:,:,2],typ[mask,None]]
            idx=idx[np.all(idx>=0,axis=1)]
            if len(idx):out.append(idx)
    return out

def run(N,ds,cell,groups):
    P=np.empty((len(cell),len(ds)),dtype=np.int32)
    npr=0;rr=[];cc=[];vv=[];rd=[];denom=[]
    for d,vec in enumerate(ds):
        S,key,M=stencil(vec)
        keys=[(*key(t),j) for t,j in cell]
        lookup={k:npr+l for l,k in enumerate(sorted(set(keys)))}
        P[:,d]=[lookup[k] for k in keys];npr+=len(lookup)
        rows={}
        for (x,y,j),col in lookup.items():
            for X,Y,l,w in S[j]:
                k=x+X,y+Y,l
                if k not in rows:
                    rows[k]=len(rd);rd.append(d);denom.append(M)
                rr.append(rows[k]);cc.append(col);vv.append(w)
    D=sparse.csc_matrix((vv,(rr,cc)),shape=(len(rd),npr),dtype=np.int64)
    rd=np.array(rd);M=np.array(denom,dtype=np.int64)
    sq=np.array([norm2(d) for d in ds],dtype=np.int64)[rd]
    rhs=M/np.sqrt(sq)
    def inc(cols):
        ptr=np.r_[0,np.cumsum([len(x) for x in cols])]
        return sparse.csc_matrix((np.ones(int(ptr[-1]),dtype=np.int64),
                                  np.concatenate(cols),ptr),shape=(npr,len(cols)))
    A0=D@inc(P)
    def opt(A,r):
        f=linprog(-r,A_ub=A,b_ub=rhs,bounds=(0,None),method="highs",
                  options={"time_limit":16})
        if not f.success:return None
        return -f.fun,f.x,-f.ineqlin.marginals
    A=A0;rew=np.ones(len(cell),dtype=np.int64)
    init=opt(A,rew)
    if init is None:
        print("  singleton timeout",flush=True);return
    val,x,dual=init;oval=val
    den=10**9
    yi=np.rint(np.maximum(dual,0)*den).astype(np.int64)
    low=int(min(A0.T@yi))
    up_rhs=[math.isqrt(int(m)**2*den**2//int(s))+1 for m,s in zip(M,sq)]
    ub=Q(sum(int(a)*b for a,b in zip(yi,up_rhs)),den*low)
    print("  rows, goal, singles:",len(rd),3*N*N/2,val,flush=True)
    if val>=3*N*N/2-1e-8:return
    GG=[(idx,[np.unique(P[idx[0],d],return_index=True)[1] for d in range(len(ds))])
        for idx in groups]
    used=set();extra=[]
    for step in range(6):
        price=D.T@dual
        cand=[];best=float("inf")
        for g,(idx,reps) in enumerate(GG):
            cost=sum(price[P[idx[:,r],d]].sum(axis=1) for d,r in enumerate(reps))
            best=min(best,float(cost.min()))
            for j in np.flatnonzero(cost<4-1e-8):
                if (g,int(j)) not in used:cand.append((cost[j],g,int(j)))
        if not cand:
            print("  no violated motifs; cheapest",best,flush=True);break
        nex=heapq.nsmallest(96,cand)
        for _,g,j in nex:
            idx,reps=GG[g]
            extra.append(np.concatenate([P[idx[j,r],d] for d,r in enumerate(reps)]))
            used.add((g,j))
        A=sparse.hstack([A0,D@inc(extra)],format="csc")
        rew=np.r_[np.ones(len(cell),dtype=np.int64),np.full(len(extra),4,dtype=np.int64)]
        sol=opt(A,rew)
        if sol is None:
            print("  mixture timeout",flush=True);return
        val,x,dual=sol
        print("  round, min charge, motif columns, reward:",step,best,len(extra),val,flush=True)
        if val>oval+1e-5:
            w=np.floor(np.maximum(x,0)*den).astype(np.int64)
            load=A@w
            cap=[v-1 for v in up_rhs]
            fac=min([Q(1)]+[Q(b,int(a)) for a,b in zip(load,cap) if a>b])
            w=np.array([int(fac*int(a)) for a in w],dtype=np.int64)
            assert all(int(a)<=b for a,b in zip(A@w,cap))
            lb=Q(int(rew@w),den)
            print("  certified singleton upper, mixture lower, separation:",ub,lb,lb>ub,
                  "nonzero motifs",np.count_nonzero(w[len(cell):]),flush=True)
            if lb>ub:return True

start=time.monotonic()
for N in (4,6,8):
    cell=[(t,j) for t in it.combinations_with_replacement(range(N),3)
          for j,V in enumerate(Vs) if np.all(np.diff(V+np.array(t),axis=1)>=0)]
    G=placements(cell,N,edges)
    print("N, edge-generated placements",N,sum(map(len,G)),flush=True)
    for tag,extra in [("edges",[]),("one tilt",[(3,4,5)]),("surrounding orbit",far),
                      ("balanced tilts",near),("face tilts",face)]:
        print(tag,"axis count",len(edges)+len(extra),flush=True)
        if run(N,edges+extra,cell,G):break
        if time.monotonic()-start>235:break
    else:continue
    break
```
