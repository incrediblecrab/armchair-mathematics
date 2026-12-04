```python
import itertools as it, math, zlib, base64, time
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Recover exact witnesses on the full ordered-simplex meshes. A certificate
# with tilted load <= 1/5 works uniformly in the affine image metric,
# since (3,4,5)/5 is a difference of two points of the ordered simplex.
ds=[(0,0,1),(1,0,0),(3,4,5),(0,1,0),(1,1,0)]
per=list(it.permutations(range(3)))
E=np.eye(3,dtype=int)
Vs=[np.array([(0,0,0),E[k],E[k]+E[j],(1,1,1)]) for i,j,k in per]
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
st=list(map(stencil,ds))

def matrix(N):
    cell=[(t,j) for t in it.combinations_with_replacement(range(N),3)
          for j,V in enumerate(Vs) if np.all(np.diff(V+np.array(t),axis=1)>=0)]
    assert len(cell)==N**3
    rr=[];cc=[];vv=[];rd=[]
    for d,(S,key,M) in enumerate(st):
        rows={}
        for col,(t,j) in enumerate(cell):
            x,y=key(t)
            for X,Y,l,w in S[j]:
                k=x+X,y+Y,l
                if k not in rows:rows[k]=len(rd);rd.append(d)
                rr.append(rows[k]);cc.append(col);vv.append(w)
    A=sparse.csr_matrix((vv,(rr,cc)),shape=(len(rd),len(cell)),dtype=np.int64)
    rd=np.array(rd)
    return A,rd,np.array([v[2] for v in st],dtype=np.int64)[rd]

# Rounding only fractional residuals around an LP point. Integer floor
# contributions are subtracted BEFORE passing the problem to HiGHS.
def recover(A,M,tilt,goal,cap,x):
    for q in (60,420,2520,27720,360360):
        rhs=M*q
        rhs[tilt]=rhs[tilt]*cap.numerator//cap.denominator
        for pad in (0,1):
            lo=np.clip(np.floor(q*x+1e-7).astype(np.int64)-pad,0,q)
            hi=np.clip(np.ceil(q*x-1e-7).astype(np.int64)+pad,0,q)
            # If padding, still leave zero and one coordinates fixed.
            lo[x>1-1e-9]=q;hi[x<1e-9]=0
            idx=np.flatnonzero(hi>lo);delta=hi[idx]-lo[idx]
            b=rhs-A@lo
            if np.any(b<0):continue
            R=A[:,idx]
            need=goal*q-lo.sum()
            if need<0 or need>delta.sum():continue
            keep=R@delta>b
            B=sparse.vstack([R[keep],sparse.csr_matrix(np.ones((1,len(idx))))],format="csc")
            if len(idx):
                f=milp(np.zeros(len(idx)),integrality=np.ones(len(idx)),bounds=Bounds(0,delta),
                       constraints=LinearConstraint(B,np.r_[np.full(keep.sum(),-np.inf),need],
                                                    np.r_[b[keep],need]),
                       options={"time_limit":3.0,"mip_rel_gap":0.0})
                if f.x is None:continue
                lo[idx]+=np.rint(f.x).astype(np.int64)
            if lo.sum()==goal*q and min(lo)>=0 and np.all(A@lo<=rhs):
                g=math.gcd(q,*map(int,lo));return q//g,lo//g
    return None

for N in (6,10,12,14):
    start=time.monotonic()
    A,rd,M=matrix(N);tilt=rd==2;goal=3*N*N//2
    B=sparse.hstack([A,sparse.csr_matrix((-M*tilt)[:,None])],format="csc")
    res=linprog(np.r_[np.zeros(N**3),1],A_ub=B,b_ub=M*(~tilt),
                A_eq=np.r_[np.ones(N**3),0][None,:],b_eq=[goal],
                bounds=(0,None),method="highs",options={"time_limit":45})
    print("N, shape, LP status, optimal tilt:",N,A.shape,res.message,res.fun,flush=True)
    if not res.success:continue
    for cap in ([Q(2,9),Q(4,17)] if N==6 else [Q(1,5)]):
        if res.fun>float(cap)+1e-8:continue
        # Try first the more interior tilted optimum, then a point biased
        # toward simple coordinates using a reproducible random objective.
        ans=recover(A,M,tilt,goal,cap,res.x[:-1])
        for seed in range(3):
            if ans is not None:break
            c=np.random.default_rng(seed).integers(-100,101,N**3)
            h=np.where(tilt,M*(res.fun+float(cap))/2,M)
            f=linprog(c,A_ub=A,b_ub=h,A_eq=np.ones((1,N**3)),b_eq=[goal],
                      bounds=(0,1),method="highs",options={"time_limit":15})
            if f.success:ans=recover(A,M,tilt,goal,cap,f.x)
        if ans is None:
            print("  no rounding at cap",cap,flush=True)
            continue
        q,w=ans;load=A@w
        assert w.sum()==q*goal and np.all(load[~tilt]<=q*M[~tilt])
        worst=[Q(int(max(load[rd==d])),q*st[d][2]) for d in range(5)]
        assert worst[2]<=cap
        print("  EXACT full reward; q, nonzero, exact maximum loads:",
              q,np.count_nonzero(w),worst,flush=True)
        typ='<u2' if max(w)<65536 else '<u4'
        blob=base64.b64encode(zlib.compress(w.astype(typ).tobytes(),9)).decode()
        print("  zlib(base",typ,", ordered singleton numerators), base64:",blob,flush=True)
        break
    print("  seconds",round(time.monotonic()-start,1),flush=True)
    if N>6 and ans is not None and res.fun<=.2:break
```
