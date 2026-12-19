```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time, math
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Use the actual spectral projector, without multiplying its row equations
# by x_i. This retains information at a type whose weight tends to zero.
# P=1_(0,infty)(B), T=diag(sqrt(x)) P diag(sqrt(x)).
# 0 <= T <= diag(x) in PSD order; (ETE)_ii=F for EVERY occupied i;
# (TE)_ii=(B_+)_ii >= (B_+^2)_ii/g = x_i F/g > 3x_i/4.
# For fixed E these are all affine constraints on x,T,F.
hs = """
1b5bdbbfbfd3f1 1b7acfbfb7d7f4 1bbdf3bfb7cff8 1bdadfbfafd7f0 1bdbf7e6ef73cc 1bfedfbfa7c7f0 1dbcbfe77fbbf0 1dfce75fdfeaf8 1f7cdfbfcfb3f0 1fbbeb9d7fabe8 1fd7dfafafd3f0 2bdbd7abff9bf0 357bf3bfafd7f8 3779d79fdfebf8 377bdfaf9f67d5 377bdfafafd3f0 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3f995ebfbfdbf0 3fdb5ebfafd3f0 3fdbd7aa7d9ff0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 72b7def6df4fd8 7677db7f77cbd8 767adeff6fd3f0 767bbb7f5fb3f0 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7b8d76feffd3f0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
1bbdebdfb7cff8 1bbdf7d7dfdbf0 1bbdf7efd7e3f0 1bbdf7efe7e3f0 1bbeefd7dfdbf0 1bbefbcfefebb8 1bfed79fdfdbf0 1f79efdfd7e3f0 1f7cdfbf9fe3f0 1f7dcfdfd7e3f0 1fd7dfaf9fe3f0 357be7d7dfdbf8 377bdfaf57afd6 377bdfaf9fe3f0 3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
""".split()
assert len(set(hs))==83
n=11; ii,jj=np.triu_indices(n); fac=1+(ii!=jj).astype(int); d=len(ii)
pairs=list(combinations(range(n),2))
I=np.eye(n,dtype=np.int64); J=np.ones(n,np.int64); O=0*J
def adj(h):
    E=np.zeros((n,n),np.int64)
    for k,(i,j) in enumerate(pairs):E[i,j]=E[j,i]=(int(h,16)>>k)&1
    return E
def hard(E):
    a=E@(1<<np.arange(n)); w=[0]*2048
    for s in range(1,2048):
        b=s&-s;t=s^b
        w[s]=max(w[t],1+w[t&int(a[b.bit_length()-1])])
    return w[-1]==4 and not any((w[s]<=1 and w[2047^s]<=3) or
                                (w[s]<=2 and w[2047^s]<=2) for s in range(2048))

def packed(a,b):
    return (a[ii]*b[jj]+b[ii]*a[jj])*fac
def qr(f):
    return fac*f[ii]*f[jj]

def solve(E,path=(),rounds=48,deadline=math.inf):
    rows=[];names=[];strong=[];seen=set()
    def add(x,t,f,st,name):
        r=np.r_[x,t,f].astype(np.int64)
        g=int(np.gcd.reduce(abs(r)))
        if not g:return
        r//=g;k=r.tobytes()
        if k not in seen:
            seen.add(k);rows.append(r);strong.append(st);names.append(name)
    zero=np.zeros(d,np.int64)
    def sq(f,sgn):
        add(O if sgn==1 else f*f,sgn*qr(f),0,False,("PSD",sgn,tuple(map(int,f))))
    for i in range(n):
        add(I[i],zero,0,True,("positive",i))
        add(J-4*I[i],zero,0,True,("cap",i))
        for a,b in ((0,1),(1,8),(1,4)):
            add(16*(b-a)**2*E[i]-9*b*b*I[i]-9*b*(b-2*a)*J,zero,0,True,("clip",i,a,b))
        add(-3*I[i],2*packed(I[i],E[i]),0,True,("positive-moment",i))
        for sign in (-1,1):
            add(O,sign*qr(E[i]),-sign,False,("equal-row",i,sign))
        for f in (I[i],E[i],J-E[i]):
            for sign in (-1,1):sq(f,sign)
    for i,j in pairs:
        for f in (I[i]+I[j],I[i]-I[j]):
            for sign in (-1,1):sq(f,sign)
    for v in path:add(v,zero,0,False,("branch",tuple(map(int,v))))
    add(-9*J,zero,16,True,("violation",))
    # Since a graph with one edge deleted can have a different projector,
    # no matrix from one graph is used to certify a different graph.
    bounds=[(0,.25)]*n+[(-.25,.25)]*d+[(0,1),(None,None)]
    eq=np.r_[J,np.zeros(d+2)]
    best=None
    for it in range(rounds):
        if time.monotonic()>deadline:break
        R=np.array(rows);sc=np.max(abs(R),axis=1);st=np.array(strong)
        # Shared margin on weak rows as well: exact verification below is
        # independent of the objective or feasibility tolerances of HiGHS.
        lp=linprog(np.r_[np.zeros(n+d+1),-1.],A_ub=np.c_[-R/sc[:,None],np.ones(len(R))],
                   b_ub=np.zeros(len(R)),A_eq=[eq],b_eq=[1.],bounds=bounds,method="highs-ds")
        assert lp.success,lp.message
        y=lp.x; x=y[:n]; T=np.zeros((n,n));T[ii,jj]=T[jj,ii]=y[n:n+d]
        if y[-1]<1.e-8:
            mul=np.maximum(-lp.ineqlin.marginals,0)
            use=np.flatnonzero(mul>1.e-12)
            for power in (44,52):
                z=np.rint((1<<power)*mul[use]/sc[use]).astype(np.int64)
                c=z.astype(object)@R[use].astype(object)
                # Maximize the remaining linear error over a superset:
                # four largest x coefficients, |Tij|<=1/4, 0<=F<=1.
                top=sum(sorted(map(int,c[:n]))[-4:])
                ub=top+sum(abs(int(v)) for v in c[n:n+d])+4*max(0,int(c[-1]))
                if any(z) and (ub<0 or (ub==0 and np.any((z>0)&st[use]))):
                    return True,(it+1,int(ub),4*(1<<power),len(use)),x
        old=len(rows);mine=1.
        for sign,M in ((1,T),(-1,np.diag(x)-T)):
            ev,U=np.linalg.eigh(M);mine=min(mine,ev[0])
            for k in np.flatnonzero(ev<-.0000002):
                f=np.rint(128*U[:,k]).astype(np.int64);sq(f,sign)
        best=(it+1,round(float(y[-1]),8),round(float(mine),8),round(float(y[-2]),8))
        if old==len(rows):break
    return False,best,x

start=time.monotonic();done=[];pending=[];counts=Counter()
for h in hs:
    if time.monotonic()-start>175:break
    E=adj(h);assert hard(E)
    ok,info,x=solve(E,rounds=40,deadline=start+183)
    counts[ok]+=1
    (done if ok else pending).append(h)
    if len(done)+len(pending)<=5 or ok or (len(done)+len(pending))%10==0:
        print("fixed adjacency",h,ok,info,"elapsed",round(time.monotonic()-start,1),flush=True)
print("saturated fixed-mask results",dict(counts),"unrun",83-sum(counts.values()),flush=True)
# If the linear PSD relaxation survives, use exact rational bounds for
# x_i(ET)_ij=x_j(TE)_ij on coordinate boxes. First check whether the
# obstacle is more basic: equal-row PSD infeasibility with strict violation
# can have a zero optimal shared margin because the equations come in pairs.
# Re-run a few unresolved cases with mandatory strict rows getting the
# margin instead, by outputting only a diagnostic stationary residual here.
for h in pending[:3]:
    E=adj(h)
    print("open fixed mask",h,"false twins",len(set(map(tuple,E)))<n,flush=True)
# Independently test exact single-join deletions of the first closures;
# do not count these tests as covering further deletions.
dcounts=Counter()
for h in done[:8]:
    if time.monotonic()-start>237:break
    E=adj(h)
    for i,j in pairs:
        if not E[i,j]:continue
        if time.monotonic()-start>251:break
        E[i,j]=E[j,i]=0
        if not hard(E):dcounts["partition"]+=1
        elif len(set(map(tuple,E)))<n:dcounts["merge to <=10"]+=1
        else:
            ok,info,x=solve(E,rounds=36,deadline=start+258)
            dcounts["exact fixed-deletion closure" if ok else "unresolved deletion"]+=1
        E[i,j]=E[j,i]=1
print("fixed saturated closures",len(done)," ".join(done))
print("one-deletion tests",dict(dcounts),"unrestricted optional-deletion count unchanged unless separately proved")
```
