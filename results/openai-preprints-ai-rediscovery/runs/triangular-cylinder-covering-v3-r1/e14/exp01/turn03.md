```python
import itertools as it
import math
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Fix the reward at the full half-area target. Minimize the maximum chord
# load t in direction (3,4,5), keeping all other chord loads <= 1.
# t <= 1/sqrt(18) suffices for the regular metric. t <= 1/5 would
# suffice after EVERY invertible affine deformation: with diameter 1,
# (3,4,5) is 5 times a difference of two points of the ordered simplex.
ds=[(0,0,1),(1,0,0),(3,4,5),(0,1,0),(1,1,0)]
per=list(it.permutations(range(3)))
E=np.eye(3,dtype=int)
Vs=[[tuple(np.sum([E[i] for i in p[3-j:]],axis=0,dtype=int)) if j else (0,0,0)
     for j in range(4)] for p in per]
Ws=[[(-E[i],0),(E[i]-E[j],0),(E[j]-E[k],0),(E[k],1)] for i,j,k in per]
def stencil(d):
    k=next(i for i in range(3) if d[i])
    u,v=[i for i in range(3) if i!=k]
    ns=set()
    for e in it.product([0,1],repeat=3):
        n=tuple(map(int,np.cross(d,e))); g=math.gcd(*n)
        if g:
            if next(x for x in n if x)<0:g=-g
            ns.add(tuple(x//g for x in n))
    pts=set()
    for n,m in it.combinations(sorted(ns),2):
        det=n[u]*m[v]-n[v]*m[u]
        if not det:continue
        def levels(h):return range(sum(min(x,0) for x in h),1+sum(max(x,0) for x in h))
        for a,b in it.product(levels(n),levels(m)):
            pts.add((Q(a*m[v]-b*n[v],det),Q(b*n[u]-a*m[u],det)))
    rays=set()
    for W in Ws:
        for n,b in W:
            if n@d==0:
                x,y=int(n[v]),-int(n[u]);g=math.gcd(x,y)
                rays.update([(x//g,y//g),(-x//g,-y//g)])
    rays=sorted(rays,key=lambda h:math.atan2(h[1],h[0]))
    tests=[(a+c,b+d1) if (a+c,b+d1)!=(0,0) else (-b,a)
           for (a,b),(c,d1) in zip(rays,rays[1:]+rays[:1])] or [(0,0)]
    raw=[[] for p in per]
    for j,W in enumerate(Ws):
        for X,Y in pts:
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
st=list(map(stencil,ds))
F=np.array([(0,0,0),(1,0,0),(1,1,0),(2,1,0),(2,1,1),(0,1,1),(0,0,1)])
templates=set()
for U in it.permutations(ds,3):
    if not np.dot(U[0],np.cross(U[1],U[2])):continue
    for s in it.product([-1,1],repeat=3):
        V=(F*np.array(s))@np.array(U)
        templates.add(tuple(sorted(map(tuple,V-np.array(min(map(tuple,V)))))))
templates=[np.array(t) for t in sorted(templates)]

for N in (4,6,8):
    cell=[(t,j) for t in it.combinations_with_replacement(range(N),3)
          for j,V in enumerate(Vs) if all(t[0]+a<=t[1]+b<=t[2]+c for a,b,c in V)]
    nc=len(cell);goal=3*N*N//2
    P=np.empty((nc,5),dtype=np.int32);npr=0;rr=[];cc=[];vv=[];rd=[]
    for d,(S,key,M) in enumerate(st):
        keys=[(*key(t),j) for t,j in cell]
        lookup={k:npr+l for l,k in enumerate(sorted(set(keys)))}
        P[:,d]=[lookup[k] for k in keys];npr+=len(lookup)
        rows={}
        for (x,y,j),col in lookup.items():
            for X,Y,l,w in S[j]:
                k=x+X,y+Y,l
                if k not in rows:rows[k]=len(rd);rd.append(d)
                rr.append(rows[k]);cc.append(col);vv.append(w)
    D=sparse.csc_matrix((vv,(rr,cc)),shape=(len(rd),npr),dtype=np.int64)
    rd=np.array(rd);tilt=(rd==2);M=np.array([v[2] for v in st],dtype=np.int64)[rd]
    def inc(cols):
        ptr=np.r_[0,np.cumsum([len(x) for x in cols])]
        return sparse.csc_matrix((np.ones(int(ptr[-1]),dtype=np.int64),
                                  np.concatenate(cols),ptr),shape=(npr,len(cols)))
    A0=D@inc(P)
    def opt(A,r):
        B=sparse.hstack([A,sparse.csc_matrix((-M*tilt)[:,None])],format="csc")
        f=linprog(np.r_[np.zeros(len(r)),1],A_ub=B,b_ub=M*(~tilt),
                  A_eq=np.r_[r,0][None,:],b_eq=[goal],bounds=(0,None),method="highs")
        assert f.success,f.message
        return f.fun,-f.ineqlin.marginals,f.eqlin.marginals[0]
    A=A0;r=np.ones(nc,dtype=np.int64)
    val,beta,eta=opt(A,r)
    yi=np.rint(np.maximum(0,beta)*10**9).astype(np.int64)
    s=int((yi*M*tilt).sum())
    upper_comp=int((yi*M*(~tilt)).sum())
    single_lb=Q(int(min(A0.T@yi))*goal-upper_comp,s) if s else Q(0)
    print("N, full reward, best singleton tilt load, certified tilt lower bound:",
          N,goal,val,single_lb,flush=True)
    grid=np.full((N,N,N,6),-1,dtype=np.int32)
    for i,(t,j) in enumerate(cell):grid[(*t,j)]=i
    base=np.array([t for t,j in cell]);typ=np.array([j for t,j in cell])
    groups=[]
    for T in templates:
        ok=np.all((base+T.min(axis=0)>=0)&(base+T.max(axis=0)<N),axis=1)
        if not ok.any():continue
        V=base[ok,None,:]+T[None,:,:]
        idx=grid[V[:,:,0],V[:,:,1],V[:,:,2],typ[ok,None]]
        idx=idx[np.all(idx>=0,axis=1)]
        if len(idx):
            reps=[np.unique(P[idx[0],d],return_index=True)[1] for d in range(5)]
            groups.append((idx,reps))
    extra=[];used=set()
    for step in range(10):
        prices=D.T@beta;cand=[]
        for g,(idx,reps) in enumerate(groups):
            price=sum(prices[P[idx[:,js],d]].sum(axis=1) for d,js in enumerate(reps))
            cand.extend((price[k],g,int(k)) for k in np.flatnonzero(price<4*eta-1e-10)
                        if (g,int(k)) not in used)
        if not cand:break
        for _,g,k in sorted(cand)[:128]:
            idx,reps=groups[g]
            extra.append(np.concatenate([P[idx[k,js],d] for d,js in enumerate(reps)]))
            used.add((g,k))
        A=sparse.hstack([A0,D@inc(extra)],format="csc")
        r=np.r_[np.ones(nc,dtype=np.int64),np.full(len(extra),4,dtype=np.int64)]
        val,beta,eta=opt(A,r)
        print("  motif round, tilt load:",step,val,flush=True)
    # Search for a printable SMALL integer certificate. Integer row
    # right-hand sides are rounded down exactly, including the tilt rows.
    for cap in (Q(1,5),Q(2,9),Q(4,17)):
        if val>float(cap)+1e-9:continue
        solved=False
        for q in (1,2,4,8,16,32):
            rhs=np.where(tilt,M*q*cap.numerator//cap.denominator,M*q)
            B=sparse.vstack([A,sparse.csr_matrix(r[None,:])],format="csc")
            b=np.r_[rhs,q*goal]
            # Continuous solution also supplies tight per-variable bounds
            # for local integer rounding at the larger denominators.
            lo=np.zeros(len(r));hi=np.full(len(r),q,dtype=float)
            if q>=8:
                f=linprog(np.zeros(len(r)),A_ub=A,b_ub=np.where(tilt,M*float(cap),M),
                          A_eq=r[None,:],b_eq=[goal],bounds=(0,None),method="highs")
                if not f.success:continue
                lo=np.maximum(lo,np.floor(q*f.x)-1)
                hi=np.minimum(hi,np.ceil(q*f.x)+1)
            f=milp(np.zeros(len(r)),integrality=np.ones(len(r)),bounds=Bounds(lo,hi),
                   constraints=LinearConstraint(B,np.r_[np.full(len(rhs),-np.inf),q*goal],b),
                   options={"time_limit":4.})
            if f.x is None:continue
            w=np.rint(f.x).astype(np.int64)
            assert min(w)>=0 and r@w==q*goal and np.all(A@w<=rhs)
            actual=Q(int(max((A@w)[tilt])),int(M[tilt][0])*q)
            print("  EXACT cap, denominator, actual tilt, strict motif gain:",
                  cap,q,actual,actual<single_lb,flush=True)
            print("  singleton coefficients (cell index, numerator):",
                  [(i,int(w[i])) for i in range(nc) if w[i]],flush=True)
            print("  motif coefficients (projection keys, numerator):",
                  [(extra[i].tolist(),int(a)) for i,a in enumerate(w[nc:]) if a],flush=True)
            solved=True;break
        if solved:break
```
