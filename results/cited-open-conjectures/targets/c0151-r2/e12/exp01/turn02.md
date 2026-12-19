```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import time, math
from itertools import combinations
from fractions import Fraction as Q
from collections import Counter
import numpy as np
from scipy.optimize import linprog
import sympy as sp

free = """
1b5bdbbfbfd3f1 1b7acfbfb7d7f4 1bbdf3bfb7cff8 1bdadfbfafd7f0 1bdbf7e6ef73cc 1bfedfbfa7c7f0 1dbcbfe77fbbf0 1dfce75fdfeaf8 1f7cdfbfcfb3f0 1fbbeb9d7fabe8 1fd7dfafafd3f0 2bdbd7abff9bf0 357bf3bfafd7f8 3779d79fdfebf8 377bdfaf9f67d5 377bdfafafd3f0 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3f995ebfbfdbf0 3fdb5ebfafd3f0 3fdbd7aa7d9ff0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 72b7def6df4fd8 7677db7f77cbd8 767adeff6fd3f0 767bbb7f5fb3f0 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7b8d76feffd3f0 7baf7e6f5fabf0 7baf7e775f9bf0 7b8d76feffd3f0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
"""
twins = """
1bbdebdfb7cff8 1bbdf7d7dfdbf0 1bbdf7efd7e3f0 1bbdf7efe7e3f0 1bbeefd7dfdbf0 1bbefbcfefebb8 1bfed79fdfdbf0 1f79efdfd7e3f0 1f7cdfbf9fe3f0 1f7dcfdfd7e3f0 1fd7dfaf9fe3f0 357be7d7dfdbf8 377bdfaf57afd6 377bdfaf9fe3f0 3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
"""
masks = list(dict.fromkeys(free.split()+twins.split()))
assert len(set(free.split()))==51 and len(masks)==83
n = 11
I = np.eye(n,dtype=np.int64)
one = np.ones(n,dtype=np.int64)
ii,jj = np.triu_indices(n)
d = len(ii)
def adj(h):
    A = np.zeros((n,n),dtype=np.int64)
    for k,(i,j) in enumerate(combinations(range(n),2)):
        A[i,j]=A[j,i]=(int(h,16)>>k)&1
    return A

def spectrum(h,w):
    A=adj(h)
    w=list(map(int,w))
    N=sum(w)
    p=(sp.Matrix(A.tolist())*sp.diag(*w)).charpoly().as_poly()
    roots=p.intervals(eps=sp.Rational(1,10**9))
    lo=sum(m*l*l for (l,u),m in roots if l>0)
    hi=sum(m*u*u for (l,u),m in roots if u>0)
    omega=max(len(S) for k in range(1,6) for S in combinations(range(n),k)
              if all(A[i,j] for i,j in combinations(S,2)))
    assert omega==4
    M=10**12
    print("point mask,bags,n,omega,strict clip slack numerator (den=16n²),"
          "s+/n² outward endpoints /10^12:",
          h,w,N,omega,min(16*(N-w[i])*int(A[i]@w)-9*N*N for i in range(n)),
          int(sp.floor(M*lo/N**2)),int(sp.ceiling(M*hi/N**2)),flush=True)
    if 16*lo>9*N*N:
        print("VIOLATION:",p,roots,lo,flush=True)

spectrum("777b1fbfb7d3f0",
         [914805,318917,318917,318917,1324635,1969091,1969091,1969091,298845,298845,298845])

def symprod(a,b):
    return a[ii]*b[jj]+b[ii]*a[jj]

def primitive(r):
    g=int(np.gcd.reduce(abs(r)))
    return r//max(1,g)

def residual(A,H,q):
    K=H@H.T
    assert np.max(abs(K))+q*q < 2_000_000_000
    return primitive((16*(np.maximum((K+q*q*A)**2,K**2)[ii,jj]//1)
                      -9*q**4)) if np.max(abs(K))+q*q<700_000_000 else primitive(
                      np.maximum((K+q*q*A)**2,K**2)[ii,jj]-9*(q**4//16))

def fit(A,W,steps=110):
    # Oracle only: weighted least-squares PSD correction, with either state
    # allowed at each edge. Certification uses the resulting integer Gram.
    W=np.maximum(W,0)
    rho=max(0.001,2*np.sqrt(np.mean(W**2)))
    Z=np.zeros((n,n)); U=Z.copy()
    for _ in range(steps):
        t=rho*(Z-U)/(rho+2*W)
        t1=t-2*W/(rho+2*W)
        T=np.where(A,np.minimum(t,np.maximum(t1,-0.5)),t)
        e,V=np.linalg.eigh(T+U)
        Z=(V*np.maximum(e,0))@V.T
        U+=T-Z
    q=512
    H=np.rint(q*V*np.sqrt(np.maximum(e,0))).astype(np.int64)
    return residual(A,H,q)

def lift(v):
    W=np.zeros((n,n))
    W[ii,jj]=W[jj,ii]=v/(1+(ii!=jj))
    return W

def dual(R,sc,strict,mul):
    supp=np.flatnonzero(mul>1e-12)
    if not len(supp): return None
    for how in (0,1):
        if how==0:
            y=[Q(round(float(mul[i])*(1<<42)),int(sc[i])*(1<<42)) for i in supp]
        else:
            y=[Q(float(mul[i])).limit_denominator(10**6)/int(sc[i]) for i in supp]
        den=math.lcm(*(v.denominator for v in y))
        c=[0]*d
        for i,v in zip(supp,y):
            k=v.numerator*(den//v.denominator)
            if k:
                for j,a in enumerate(R[i]):
                    c[j]+=k*int(a)
        if max(c)<0 or (max(c)==0 and any(v>0 and strict[i] for i,v in zip(supp,y))):
            return (len(supp), Q(max(c),den))
    return None

def base(A,extra=()):
    P=[*I,*(one-4*I)]
    for i in range(n):
        for a,b in ((0,1),(1,8),(1,4)):
            P.append(primitive(16*(b-a)**2*A[i]-9*b*b*I[i]-9*b*(b-2*a)*one))
    m=len(P)
    P.extend(extra)
    R=[];strict=[]
    for i,p in enumerate(P):
        for j in range(i+1):
            R.append(primitive(symprod(p,P[j])))
            strict.append(i<m and j<m)
    for i in range(n):
        R.append(primitive(8*symprod(one-I[i],A[i])-9))
        strict.append(True)
    return np.array(R), np.array(strict)

def solve(A,extra=(),inherit=(),iters=26):
    pool,st=base(A,extra)
    sc0=np.max(abs(pool),axis=1)
    poolf=pool/sc0[:,None]
    chosen=np.zeros(len(pool),dtype=bool)
    chosen[-n:]=True
    G=list(inherit)
    if not G: G.append(fit(A,np.ones((n,n))/n**2))
    squares=[]
    W=np.ones((n,n))/n**2
    for it in range(iters):
        R=np.vstack([pool[chosen],*G,*squares])
        strict=np.r_[st[chosen],np.ones(len(G),bool),np.zeros(len(squares),bool)]
        sc=np.max(abs(R),axis=1)
        res=linprog(np.r_[np.zeros(d),-1.0],A_ub=np.column_stack((-R/sc[:,None],np.ones(len(R)))),
                    b_ub=np.zeros(len(R)),A_eq=[np.r_[np.ones(d),0]],b_eq=[1],
                    bounds=[(0,None)]*d+[(None,None)],method="highs")
        if not res.success: return False,G,W,it,("LP",res.message)
        v=res.x[:-1]; W=lift(v); t=res.x[-1]
        if t<=2e-8:
            cert=dual(R,sc,strict,np.maximum(0,-res.ineqlin.marginals))
            if cert is not None: return True,G,W,it+1,cert
        z=poolf@v
        cand=np.flatnonzero((~chosen)&(z<min(t+1e-9,1e-8)))
        if len(cand):
            chosen[cand[np.argsort(z[cand])[:45]]]=True
        ev,U=np.linalg.eigh(W)
        for k in np.flatnonzero(ev < -2e-6)[:5]:
            a=np.rint(128*U[:,k]).astype(np.int64)
            squares.append(primitive(a[ii]*a[jj]))
        g=fit(A,W)
        if not any(np.array_equal(g,h) for h in G):
            G.append(g)
        elif not len(cand) and ev[0]>=-2e-6:
            break
    return False,G,W,it+1,round(float(t),8)

start=time.monotonic()
counts=Counter()
failed=[]
certs=[]
for h in masks:
    if time.monotonic()-start>204: break
    ok,G,W,it,c=solve(adj(h))
    kind="free" if h in free.split() else "twins"
    counts[kind,ok]+=1
    if ok: certs.append((h,it,c))
    else: failed.append((h,G,W))
    if (len(certs)+len(failed))%12==0:
        print("root progress",dict(counts),round(time.monotonic()-start,1),flush=True)
print("root results",dict(counts),"unrun",len(masks)-sum(counts.values()),flush=True)
print("exact root certificates: (mask, cutting rounds, dual support, sign of largest coefficient)",
      [(h,it,c[0],int(c[1]<0)*-1) for h,it,c in certs],flush=True)

# Split unresolved cells at a rational coordinate cut. Keep all parent
# spectral corrections (globally valid). Split hyperplanes are weak on both
# sides; a zero dual bound is accepted only with a strictly positive term.
for h,G,W in failed[:6]:
    if time.monotonic()-start>242: break
    A=adj(h)
    stack=[((),G,W,0)]
    opened=passed=0
    while stack and opened<62 and time.monotonic()-start<257:
        path,g,w,depth=stack.pop()
        x=w.sum(1)
        lower=np.zeros(n);upper=np.ones(n)/4
        for i,k,sign in path:
            if sign>0: lower[i]=max(lower[i],k/64)
            else: upper[i]=min(upper[i],k/64)
        pref=np.maximum(0,np.diag(w)-x*x)+0.01*(upper-lower)**2
        pref[(upper-lower)<2/64]=-1
        i=int(pref.argmax())
        if pref[i]<0:
            stack.append((path,g,w,depth))
            break
        k=int(np.clip(np.rint(64*x[i]),64*lower[i]+1,64*upper[i]-1))
        kids=[]
        for sign in (-1,1):
            child=path+((i,k,sign),)
            extra=[s*(64*I[j]-b*one) for j,b,s in child]
            ok,g2,w2,it,c=solve(A,extra,g,iters=22)
            opened+=1
            if ok: passed+=1
            else: kids.append((child,g2,w2,depth+1))
        stack.extend(kids)
    print("split",h,"tested children",opened,"certified children",passed,
          "pending cells",len(stack),"whole template certified",not stack,flush=True)
print("elapsed",round(time.monotonic()-start,2),flush=True)
```
