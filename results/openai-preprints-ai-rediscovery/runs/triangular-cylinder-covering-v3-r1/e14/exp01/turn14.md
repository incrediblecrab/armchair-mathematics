```python
import itertools as it, math, zlib, base64, time
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Extend the full-reward five-axis test to *every* affine image, not just
# the regular metric. In diameter-one coordinates set v_i = V_i-V_0.
# The exceptional vector is d = v_1+v_2+3*v_3. Put x,y,z equal to
# |V3-V2|^2, |V2-V1|^2, |V3-V1|^2. The weighted variance identity gives
# |d|^2 <= 25 - (3*x+y+3*z). Thus chord caps (in the unnormalized axes)
# 1, (3-x)/2, 1/5+(3*x+y+3*z)/250, (3-y)/2, (3-z)/2 are sufficient:
# these are the tangent lower bounds to reciprocal square roots at 1,25.
# They are AFFINE. Therefore eight full-reward corner certificates imply
# the bound throughout [0,1]^3 by mixing them with trilinear weights.
ds=[(0,0,1),(1,0,0),(3,4,5),(0,1,0),(1,1,0)]
per=list(it.permutations(range(3)))
E=np.eye(3,dtype=int)
Vs=[np.array([(0,0,0),E[k],E[j]+E[k],(1,1,1)]) for i,j,k in per]
Ws=[[(-E[i],0),(E[i]-E[j],0),(E[j]-E[k],0),(E[k],1)] for i,j,k in per]
def stencil(d):
    k=next(i for i in range(3) if d[i]);u,v=[i for i in range(3) if i!=k]
    ns=set()
    for e in it.product([0,1],repeat=3):
        n=tuple(map(int,np.cross(d,e)));g=math.gcd(*n)
        if g:
            if next(t for t in n if t)<0:g=-g
            ns.add(tuple(x//g for x in n))
    pts=set()
    def levels(n):return range(sum(min(x,0) for x in n),1+sum(max(0,x) for x in n))
    for n,m in it.combinations(sorted(ns),2):
        D=n[u]*m[v]-n[v]*m[u]
        if D:
            for a,b in it.product(levels(n),levels(m)):
                pts.add((Q(a*m[v]-b*n[v],D),Q(b*n[u]-a*m[u],D)))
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
                h=min(hi)-max(lo)
                if h>0:
                    for l,(a,b) in enumerate(tests):
                        if all(n[u]*a+n[v]*b<=0 for n in side):raw[j].append((X,Y,l,h))
    sc=math.lcm(d[k],*(z.denominator for s in raw for r in s for z in r[:2]))
    M=math.lcm(*(r[3].denominator for s in raw for r in s))
    packed=[[(int(X*sc),int(Y*sc),l,int(w*M)) for X,Y,l,w in s] for s in raw]
    return packed,lambda t:((t[u]*d[k]-t[k]*d[u])*(sc//d[k]),
                            (t[v]*d[k]-t[k]*d[v])*(sc//d[k])),M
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
    return (sparse.csr_matrix((vv,(rr,cc)),shape=(len(rd),len(cell)),dtype=np.int64),
            np.array(rd),np.array([st[i][2] for i in rd],dtype=np.int64))
def recover(A,rd,M,C,goal,x):
    for q in (4,8,12,24,60,120,420,2520,27720,360360):
        rhs=np.array([q*int(m)*C[i].numerator//C[i].denominator for i,m in zip(rd,M)],
                     dtype=np.int64)
        for pad in (0,1):
            lo=np.clip(np.floor(q*x+1e-8).astype(np.int64)-pad,0,q)
            hi=np.clip(np.ceil(q*x-1e-8).astype(np.int64)+pad,0,q)
            lo[x>1-1e-9]=q;hi[x<1e-9]=0
            idx=np.flatnonzero(hi>lo);delta=hi[idx]-lo[idx]
            b=rhs-A@lo;need=q*goal-lo.sum()
            if np.any(b<0) or need<0 or need>delta.sum():continue
            R=A[:,idx];keep=R@delta>b
            if len(idx):
                B=sparse.vstack([R[keep],sparse.csr_matrix(np.ones((1,len(idx))))],format="csc")
                h=milp(np.zeros(len(idx)),integrality=np.ones(len(idx)),bounds=Bounds(0,delta),
                       constraints=LinearConstraint(B,np.r_[np.full(keep.sum(),-np.inf),need],
                                                    np.r_[b[keep],need]),
                       options={"time_limit":1.25})
                if h.x is None:continue
                lo[idx]+=np.rint(h.x).astype(np.int64)
            if lo.sum()==q*goal and min(lo)>=0 and np.all(A@lo<=rhs):
                g=math.gcd(q,*map(int,lo));return q//g,lo//g
    return None

remaining=set(it.product((0,1),repeat=3))
start=time.monotonic()
for N in (2,4,6,8,10):
    A,rd,M=matrix(N);tilt=rd==2;goal=3*N*N//2
    B=sparse.hstack([A,sparse.csr_matrix((-M*tilt)[:,None])],format="csc")
    for x,y,z in sorted(remaining):
        C=[Q(1),Q(3-x,2),Q(1,5)+Q(3*x+y+3*z,250),Q(3-y,2),Q(3-z,2)]
        rhs=np.array([float(c) for c in C])[rd]*M
        f=linprog(np.r_[np.zeros(N**3),1],A_ub=B,b_ub=rhs*(~tilt),
                  A_eq=np.r_[np.ones(N**3),0][None,:],b_eq=[goal],
                  bounds=(0,None),method="highs",options={"time_limit":15})
        if not f.success:
            print("LP failed",N,(x,y,z),f.message,flush=True);continue
        print("N, metric corner, optimal tilt, required cap:",N,(x,y,z),f.fun,C[2],flush=True)
        if f.fun>float(C[2])+1e-8:continue
        ans=recover(A,rd,M,C,goal,f.x[:-1])
        for seed in range(2):
            if ans is not None:break
            h=rhs.copy();h[tilt]=M[tilt]*(f.fun+float(C[2]))/2
            g=linprog(np.random.default_rng(seed).integers(-100,101,N**3),A_ub=A,b_ub=h,
                      A_eq=np.ones((1,N**3)),b_eq=[goal],bounds=(0,1),method="highs",
                      options={"time_limit":10})
            if g.success:ans=recover(A,rd,M,C,goal,g.x)
        if ans is not None:
            q,w=ans;load=A@w
            worst=[Q(int(max(load[rd==d])),st[d][2]*q) for d in range(5)]
            assert w.sum()==q*goal and all(a<=b for a,b in zip(worst,C))
            typ='<u2' if max(w)<65536 else '<u4'
            blob=base64.b64encode(zlib.compress(w.astype(typ).tobytes(),9)).decode()
            print("  EXACT q, max loads, integer array format:",q,tuple(map(str,worst)),typ,flush=True)
            print(" ",blob,flush=True)
            remaining.remove((x,y,z))
    print("uncertified metric corners:",sorted(remaining),flush=True)
    if not remaining or time.monotonic()-start>215:break
```
