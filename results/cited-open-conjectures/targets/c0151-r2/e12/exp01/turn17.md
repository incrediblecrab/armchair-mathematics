```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import base64, json, math, time, zlib
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.linalg import solve

hs = """
1b5bdbbfbfd3f1 1b7acfbfb7d7f4 1bbdf3bfb7cff8 1bdadfbfafd7f0 1bdbf7e6ef73cc 1bfedfbfa7c7f0 1dbcbfe77fbbf0 1dfce75fdfeaf8 1f7cdfbfcfb3f0 1fbbeb9d7fabe8 1fd7dfafafd3f0 2bdbd7abff9bf0 357bf3bfafd7f8 3779d79fdfebf8 377bdfaf9f67d5 377bdfafafd3f0 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3f995ebfbfdbf0 3fdb5ebfafd3f0 3fdbd7aa7d9ff0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 72b7def6df4fd8 7677db7f77cbd8 767adeff6fd3f0 767bbb7f5fb3f0 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7b8d76feffd3f0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
1bbdebdfb7cff8 1bbdf7d7dfdbf0 1bbdf7efd7e3f0 1bbdf7efe7e3f0 1bbeefd7dfdbf0 1bbefbcfefebb8 1bfed79fdfdbf0 1f79efdfd7e3f0 1f7cdfbf9fe3f0 1f7dcfdfd7e3f0 1fd7dfaf9fe3f0 357be7d7dfdbf8 377bdfaf57afd6 377bdfaf9fe3f0 3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
""".split()
assert len(set(hs)) == 83
n = 11
I = np.eye(n, dtype=np.int64)
ids = np.arange(2048)
bits = ((ids[:, None] >> np.arange(n)) & 1).astype(np.int64)
bit = 1 << np.arange(n)
pairs = list(combinations(range(n), 2))

def adj(h):
    E = np.zeros((n,n), np.int64)
    for k,(i,j) in enumerate(pairs):
        E[i,j] = E[j,i] = (int(h,16)>>k)&1
    return E

def choices(E, mandatory=0):
    a=E@bit
    w=[0]*2048
    for s in range(1,2048):
        b=s&-s; t=s^b
        w[s]=max(w[t],1+w[t&int(a[b.bit_length()-1])])
    w=np.array(w)
    if w[-1]<4 or np.any(((w<=1)&(w[::-1]<=3))|((w<=2)&(w[::-1]<=2))):
        return None
    C=[]
    for j in range(n):
        S=ids[(ids&a[j])==ids]
        req=sum(1<<(v if u==j else u) for e,(u,v) in enumerate(pairs)
                if mandatory>>e&1 and j in (u,v))
        S=S[(S&req)==req]
        other=2047^(1<<j)
        for p,q in ((1,3),(2,2),(3,1)):
            L=ids[((ids&other)==ids)&(w<=p)&(w[ids^other]<=q)]
            if len(L):
                S=S[np.all(w[S[:,None]&L[None,:]]>=p,axis=1)]
        assert int(a[j]) in S
        C.append(S)
    return C

def pd(X):
    b=[[int(z) for z in row] for row in X]; last=1
    for i in range(len(b)):
        p=b[i][i]
        if p<=0:return False
        for j in range(i+1,len(b)):
            for k in range(j,len(b)):
                b[j][k]=(p*b[j][k]-b[i][j]*b[i][k])//last
        last=p
    return True

def task(E,C,deadline):
    owner=np.repeat(np.arange(n),list(map(len,C)))
    r=bits[np.concatenate(C)]
    diff=r-E[:,owner].T
    take=np.flatnonzero(np.any(diff!=0,axis=0))
    atoms=np.c_[I[owner],diff[:,take]]
    m=atoms.shape[1]; ix,jx=np.triu_indices(m); f=1+(ix!=jx).astype(int); d=len(f)
    L=np.c_[I,np.zeros((n,len(take)),np.int64)]
    N=np.c_[E,I[:,take]]
    YY=N[:,:,None]*N[:,None,:]
    ZZ=L[:,:,None]*N[:,None,:]+N[:,:,None]*L[:,None,:]
    P=np.column_stack([1-4*I[owner]]+
        [16*(b-a)**2*r-9*b*b*I[owner]-9*b*(b-2*a) for a,b in ((0,1),(1,8),(1,4))])
    scale=np.array([1<<(int(u)-1).bit_length() for u in np.max(abs(P),axis=0)])
    B=np.c_[-(YY[:-1]-YY[-1])[:,ix,jx].T,-.5*ZZ[:,ix,jx].T]
    c0=YY[-1,ix,jx]; z0=d+n-1; end=z0+n; vlen=end+P.shape[1]+1
    G=np.zeros((len(r),vlen))
    G[:,:d]=-atoms[:,ix]*atoms[:,jx]*f
    G[np.arange(len(r)),z0+owner]=.75
    G[:,end:-1]=-P/scale
    G[:,-1]=1.
    def unpack(v):
        A=np.empty((m,m),dtype=v.dtype)
        A[ix,jx]=A[jx,ix]=v
        return A
    def cert(v):
        for power in (17,24,30):
            K=1<<power
            if np.max(abs(v[:-1]))*K>2**46:continue
            y=np.rint(v[d:z0]*K).astype(np.int64);y=np.r_[y,K-int(y.sum())]
            z=np.maximum(0,np.rint(v[z0:end]*K)).astype(np.int64)
            lam=np.maximum(0,np.rint(v[end:-1]*K/scale)).astype(np.int64)
            H=unpack(np.rint(v[:d]*K).astype(np.int64))
            # Use Python integers throughout the proof, independently of
            # solver conditioning or any possible native integer overflow.
            Z=H.astype(object)
            M2=2*sum(int(t)*a.astype(object) for t,a in zip(y,YY))
            M2+=sum(int(t)*a.astype(object) for t,a in zip(z,ZZ))
            delta=0
            for _ in range(27):
                Z1=Z+delta*np.eye(m,dtype=object)
                if pd(Z1) and pd(2*Z1-M2):break
                delta=max(1,2*delta)
            else:continue
            a=atoms.astype(object)
            cc=16*(np.sum((a@Z1)*a,axis=1)+P.astype(object)@lam.astype(object))-12*z[owner]-9*K
            if max(cc)<0:
                packet=dict(K=K,y=y.tolist(),z=z.tolist(),lam=lam.tolist(),
                            H=list(map(int,Z1[ix,jx])),take=take.tolist())
                return (int(max(cc)),16*K,len(owner),m),packet
        return None
    v=np.zeros(vlen);v[d:z0]=1/n;v[z0:end]=.03;v[end:-1]=.004
    # The previous constant 5I was not always above the row-multiplier
    # matrix. Initialize BOTH log-det cones with a certified interior slack.
    M0=unpack(c0-B@v[d:end])
    v[:d]=(np.eye(m)*(2+np.max(np.sum(abs(M0),axis=1))))[ix,jx]
    v[-1]=2-min(G@v)
    def eval0(v,need):
        slack=G@v;t=v[z0:-1]
        if min(slack)<=0 or min(t)<=0:return None
        h0=unpack(v[:d]);h1=unpack(v[:d]+B@v[d:end]-c0)
        try:
            chol=[np.linalg.cholesky(h) for h in (h0,h1)]
        except np.linalg.LinAlgError:return None
        obj=v[-1]-mu*(np.log(slack).sum()+np.log(t).sum()+sum(2*np.log(c.diagonal()).sum() for c in chol))
        if not need:return obj
        gx=G/slack[:,None]
        g=-gx.sum(0);g[z0:-1]-=1/t
        H=gx.T@gx;zr=np.arange(z0,vlen-1);H[zr,zr]+=1/t**2
        for k,h in enumerate((h0,h1)):
            inv=np.linalg.inv(h)
            grad=-inv[ix,jx]*f
            hh=(inv[ix[:,None],ix]*inv[jx[:,None],jx]+inv[ix[:,None],jx]*inv[jx[:,None],ix])*(f[:,None]*f)/2
            g[:d]+=grad;H[:d,:d]+=hh
            if k:
                g[d:end]+=B.T@grad
                tmp=hh@B;H[:d,d:end]+=tmp;H[d:end,:d]+=tmp.T;H[d:end,d:end]+=B.T@tmp
        g*=mu;g[-1]+=1
        return obj,g,mu*H
    last=None
    for mu in (.015,.0018,.00022,.000027,.0000032,.00000038,.000000045,5e-9):
        for _ in range(32):
            if time.monotonic()>deadline:return False,("time",round(v[-1],7),len(owner)),None
            state=eval0(v,True)
            if state is None:return False,("lost interior",),None
            cur,g,H=state
            if v[-1]<.562499:
                cc=cert(v)
                if cc:return True,*cc
            ds=np.sqrt(np.maximum(H.diagonal(),1e-20))
            R=H/ds[:,None]/ds; R=(R+R.T)/2
            try:
                step=-solve(R+np.eye(vlen)*1e-11,g/ds,assume_a="pos",check_finite=False)/ds
            except np.linalg.LinAlgError:
                return False,("conditioning",round(v[-1],7)),None
            change=float(g@step)
            if -change<.06*mu:break
            t=1.
            for _ in range(52):
                w=v+t*step; val=eval0(w,False)
                if val is not None and val<=cur+.02*t*change:v=w;break
                t*=.5
            else:break
        # The duality gap of the log-det oracle is for diagnostics only.
        if last is not None and mu<3e-5 and v[-1]>.566 and last-v[-1]<.001:
            break
        last=v[-1]
    cc=cert(v) if v[-1]<.562503 else None
    return (True,*cc) if cc else (False,("open",round(v[-1],8),len(owner)),None)

start=time.monotonic(); fixed=[]; opened=[]; robust=[]; saved=False
for h in hs[:51]:
    if time.monotonic()-start>85:break
    E=adj(h)
    ok,info,packet=task(E,[np.array([a]) for a in E@bit],min(start+94,time.monotonic()+3.5))
    (fixed if ok else opened).append(h)
    print("fixed twin-free",h,ok,info,"elapsed",round(time.monotonic()-start,1),flush=True)
    if ok and not saved and h in ("357bf3bfafd7f8","3779d79fdfebf8","1bbdf3bfb7cff8"):
        payload=zlib.compress(json.dumps(packet,separators=(",",":")).encode(),9)
        print("replayable fixed-mask certificate",h,"zlib+base85",base64.b85encode(payload).decode(),flush=True)
        saved=True
# A saturated template with identical rows is directly a <=10-type blowup
# when its joins are fixed. This is NOT a reduction for arbitrary deletions.
assert sum(len(set(map(tuple,adj(h))))<n for h in hs)==32
print("fixed-adjacency exact new-run passes",len(fixed),"plus 32 exact twin merges; unresolved tested",opened,flush=True)

prior=set("""
1bdbf7e6ef73cc 1fbbeb9d7fabe8 2bdbd7abff9bf0 72b7def6df4fd8
1b5bdbbfbfd3f1 1b7acfbfb7d7f4 1bbdf3bfb7cff8 1bdadfbfafd7f0 1bfedfbfa7c7f0 1dbcbfe77fbbf0
1dfce75fdfeaf8 1f7cdfbfcfb3f0 1fd7dfafafd3f0 377bdfaf9f67d5 377bdfafafd3f0 3f995ebfbfdbf0
3fdbd7aa7d9ff0 767adeff6fd3f0 767bbb7f5fb3f0 7b8d76feffd3f0
1bbdebdfb7cff8 1bbdf7d7dfdbf0 1bbdf7efd7e3f0 1bbdf7efe7e3f0 1bbeefd7dfdbf0
1bbefbcfefebb8 1bfed79fdfdbf0 1f79efdfd7e3f0 1f7cdfbf9fe3f0 1f7dcfdfd7e3f0
1fd7dfaf9fe3f0 357be7d7dfdbf8 377bdfaf57afd6 377bdfaf9fe3f0
""".split())
assert len(prior)==34
pool=[h for h in hs if h not in prior]
cases=[]
for h in pool:
    E=adj(h);C=choices(E)
    cases.append((sum(map(len,C)),h))
for _,h in sorted(cases):
    if time.monotonic()-start>184:break
    E=adj(h);C=choices(E)
    ok,info,packet=task(E,C,min(start+191,time.monotonic()+8))
    print("robust",h,ok,info,"elapsed",round(time.monotonic()-start,1),flush=True)
    if ok:robust.append(h)
# Branch on joins and recompute the structural neighborhood filter after
# deletion. Verify each positive branch and each negative branch separately.
for _,h in sorted(cases)[:6]:
    if h in robust or time.monotonic()-start>235:continue
    stack=[(adj(h),0)];leaves=nodes=0
    while stack and nodes<32 and time.monotonic()-start<254:
        E,mandatory=stack.pop();nodes+=1
        C=choices(E,mandatory)
        if C is None:leaves+=1;continue
        ok,info,_=task(E,C,min(start+260,time.monotonic()+5))
        if ok:leaves+=1;continue
        cands=[]
        for e,(i,j) in enumerate(pairs):
            if not E[i,j] or mandatory>>e&1:continue
            s=np.mean((C[i]>>j)&1);t=np.mean((C[j]>>i)&1)
            if 0<s<1 and 0<t<1:
                cands.append(((len(C[i])+len(C[j]))*(s*(1-s)+t*(1-t)),e,i,j))
        if not cands:stack.append((E,mandatory));break
        _,e,i,j=max(cands);E0=E.copy();E0[i,j]=E0[j,i]=0
        stack.extend([(E,mandatory|(1<<e)),(E0,mandatory)])
    print("optional edge tree",h,nodes,leaves,len(stack),flush=True)
    if not stack:robust.append(h)
print("new unrestricted optional-deletion closures",robust,"cumulative",34+len(robust),"/83")
```
