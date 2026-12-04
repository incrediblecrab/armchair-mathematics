```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import hashlib, json, math, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

start=time.monotonic()
warnings.filterwarnings("ignore",category=OptimizeWarning)
opt=dict(method="highs-ds",options={"threads":1})
V=np.array([[(s>>i).bit_count() for i in range(7)] for s in range(128)])
dn=[sum(1<<int(t) for t in np.flatnonzero(np.all(V<=v,axis=1))) for v in V]
up=[sum(1<<t for t in range(128) if dn[t]>>s&1) for s in range(128)]
def walk(pool,K):
    yield K
    while pool:
        b=pool&-pool;s=b.bit_length()-1;pool^=b
        yield from walk(pool&~up[s],K|dn[s])
base=dn[63]|dn[64]
rows=[]
for K in walk(((1<<127)-1)&~base,base):
    ms=tuple(s for s in range(128) if up[s]&K==1<<s)
    ns=tuple(s for s in range(128) if dn[s]&~K==1<<s)
    H=(V[list(ns),None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),**opt)
    if lp.success:
        z=[Fraction(float(x)).limit_denominator(10000) for x in lp.x]
        d=math.lcm(*(t.denominator for t in z))
        v=np.array([int(t*d) for t in z])
        assert min(v)>=0 and min(H@v)>0
        rows.append((K>>64,ms,ns))
assert len(rows)==1111

rays=[tuple(int(i>=j) for i in range(6)) for j in range(6)]
index={r:i for i,r in enumerate(rays)}
tight=[63^(1<<j) for j in range(6)];cones=[tuple(range(6))]
for s in range(32):
    v=[1-2*(s>>i&1) for i in range(6)]
    level=[sum(a*b for a,b in zip(r,v)) for r in rays]
    for i,x in enumerate(level):
        if not x:tight[i]|=1<<(6+s)
    nxt=[]
    for C in cones:
        p=[i for i in C if level[i]>0];q=[i for i in C if level[i]<0]
        if not p or not q:nxt.append(C);continue
        middle=[i for i in C if not level[i]]
        for i in p:
            for j in q:
                eq=tight[i]&tight[j]
                if any(k not in (i,j) and tight[k]&eq==eq for k in C):continue
                t=tuple(level[i]*b-level[j]*a for a,b in zip(rays[i],rays[j]))
                g=math.gcd(*t);t=tuple(a//g for a in t)
                k=index.get(t)
                if k is None:
                    k=len(rays);index[t]=k;rays.append(t);tight.append(eq|1<<(6+s))
                middle.append(k)
        nxt.extend([tuple(sorted(set(p+middle))),tuple(sorted(set(q+middle)))])
    cones=nxt
assert (len(rays),len(cones))==(18,21)
R=np.array(rays,dtype=np.int64)
L=np.abs(R@(1-2*((np.arange(64)[:,None]>>np.arange(6))&1)).T)
def project(x,B):return sum(((x>>i)&1)<<k for k,i in enumerate(B))
def embed(x,B):return sum(((x>>k)&1)<<i for k,i in enumerate(B))
@lru_cache(None)
def options(k,J):
    N=1<<k
    w=np.array([[1-2*((s&x).bit_count()%2) for s in range(N)] for x in range(N)])
    T=(np.arange(3**N)[:,None]//(3**np.arange(N)))%3-1;Z=T@w
    legal=(((Z!=0)@(1<<np.arange(N)))&~J)==0
    domains=(T!=0)@(1<<np.arange(N))
    out=[]
    for u in range(-N,N+1):
        p=np.unique(domains[legal&(Z[:,0]==u)])
        if len(p):out.append((u,((p[:,None]>>np.arange(N))&1).astype(np.int32)))
    return out
bad=-1000000
@lru_cache(None)
def profile(m,B,J):
    N=1<<len(B);other=tuple(i for i in range(m) if i not in B)
    A=np.zeros((1<<len(other),len(R),N),dtype=np.int32)
    for x in range(64):A[project(x,other),:,project(x,B)]+=L[:,x]
    opt=options(len(B),J);dp={0:np.zeros(len(R),dtype=np.int32)}
    for a in A:
        value=[(u,a.sum(1)-(a@P.T).min(1)) for u,P in opt];nd={}
        for i,p in dp.items():
            for j,v in value:
                h=i+j
                if h in nd:np.maximum(nd[h],p+v,out=nd[h])
                else:nd[h]=p+v
        dp=nd
    bound=np.full((65,len(R)),bad,dtype=np.int64)
    for u,p in dp.items():
        if u>=0:bound[u<<(6-m)]=p
    return bound

pairs=[[(i,j) for k,i in enumerate(C) for j in C[k:]] for C in cones]
I,T=np.array([p for block in pairs for p in block]).T
starts=np.cumsum([0]+[len(block) for block in pairs[:-1]])
COST=((np.arange(64)[:,None]>>np.arange(6))&1)@(R[I]*R[T]).T
@lru_cache(None)
def ratios(M):
    p=Fraction(M,64);alts={Fraction(a,b) for b in range(1,15) for a in range(1,b+1)}
    alts|={p,(1+p)/2,p*p,(p+p*p)/2}
    return [(t.numerator,t.denominator) for t in sorted(alts,key=lambda t:(abs(p-t),t)) if t>=p*p]
def oldmiss(h,M,ss):
    if h[0]==bad or M in (0,64):return []
    H=h[I]*h[T];done=np.zeros(len(cones),dtype=bool)
    for a,b in ratios(M):
        Z=(4096*a-M*M*b)*((b-a)*COST[63]+a*COST[list(ss)])-a*b*H
        done|=np.any(np.minimum.reduceat(Z,starts,axis=1)>=0,axis=0)
        if done.all():break
    return np.flatnonzero(~done).tolist()

# NEW: on the normalized chamber, excluded masks must cost >=1 too.
# Encode A c <= b for c_i=r_i^2, allowing NEGATIVE coefficients and
# RHS for the excluded-mask rows. Use actual 7D rays so no Cauchy
# splitting parameter is needed for the prescribed heavy mean M/64.
def bits(s):return [(s>>i)&1 for i in range(7)]
@lru_cache(None)
def chamber(ms,ns):
    A=[bits(s) for s in ms]+[[-v for v in bits(s)] for s in ns]
    b=[1]*len(ms)+[-1]*len(ns)
    for i in range(7):
        a=[0]*7;a[i]=-1
        if i:a[i-1]=1
        A.append(a);b.append(0)
    return A,b

@lru_cache(None)
def lift(k,lo,hi):
    # For r6/r5 in [lo,hi], lift every lower ray to both boundaries.
    # With no upper boundary use the pure heavy ray instead. This
    # spans the band: decompose r_low first, then interpolate heights.
    U=[];src=[];factor=[]
    for x in (lo,hi):
        if x is None:
            U.append([0]*6+[1]);src.append(0);factor.append(0)
        else:
            a,b=x
            for i in cones[k]:
                U.append((b*R[i]).tolist()+[a*int(R[i,-1])])
                src.append(i);factor.append(b)
    U=np.array(U,dtype=np.int64);p,q=np.triu_indices(len(U))
    return U[:,-1],np.array(src),np.array(factor),p,q,U[p]*U[q]

stats=Counter()
def certificate(h,M,ms,ns,k,lo,hi):
    height,src,factor,p,q,X=lift(k,lo,hi)
    u=height*M+h[src]*factor
    rhs=u[p]*u[q]
    A,b=chamber(ms,ns)
    A=list(A);b=list(b)
    for direction,x in [(1,lo),(-1,hi)]:
        if x is None:continue
        a,d=x
        A.append([0]*5+[direction*a*a,-direction*d*d]);b.append(0)
    A=np.array(A,dtype=np.int64);b=np.array(b,dtype=np.int64)
    E=X@A.T
    # Seek nonnegative multipliers y for which
    # y.b <= 4096 and (A^T y).(v*w) >= u(v)u(w) for ALL ray pairs.
    # Expanding with nonnegative conic coefficients then proves the
    # squared comparison at every r in the band and chamber.
    lp=linprog(np.ones(len(b)),A_ub=np.vstack([-E,b]),b_ub=np.r_[-rhs,4096],**opt)
    if not lp.success:
        stats["no LP proposal"]+=1
        return None
    for limit in (10000,10000000):
        fs=[Fraction(max(0.,float(z))).limit_denominator(limit) for z in lp.x]
        d=math.lcm(*(z.denominator for z in fs))
        yy=[int(z*d) for z in fs]
        big=max(sum(yy)*max(1,int(np.abs(E).max())),d*max(4096,int(rhs.max())))
        typ=np.int64 if big<2**62 else object
        y=np.array(yy,dtype=typ)
        if int(b@y)<=4096*d and all(int(v)>=d*int(t) for v,t in zip(E@y,rhs)):
            stats["exact rational band certificates"]+=1
            return (d,[(j,z) for j,z in enumerate(yy) if z])
    stats["not reconstructed"]+=1
    return None

cuts=[(1,1),(5,4),(3,2),(2,1),(3,1),None]
def bands(h,M,ms,ns,k,l,r):
    a=certificate(h,M,ms,ns,k,cuts[l],cuts[r])
    if a is not None:return [(l,r,a)]
    if r==l+1:return None
    t=(l+r)//2
    x=bands(h,M,ms,ns,k,l,t)
    if x is None:return None
    y=bands(h,M,ms,ns,k,t,r)
    return None if y is None else x+y

cnt=Counter();before=Counter();after=Counter();res=[];digest=hashlib.sha256()
for J,ms,ns in rows:
    m=sum(J>>(1<<i)&1 for i in range(6))
    h=np.minimum.reduce([profile(m,B,sum(((J>>embed(s,B))&1)<<s for s in range(1<<len(B))))
                         for B in combinations(range(m),min(3,m))])
    deg=max(s.bit_count() for s in range(64) if J>>s&1)
    ss=tuple(s-64 for s in ms if s>=64)
    orig=[];left=[]
    for M in range(0,65,1<<(6-deg)):
        missing=oldmiss(h[M],M,ss)
        if not missing:continue
        orig.append(M);before[M]+=1;pf=[]
        for k in missing:
            bw=bands(h[M],M,ms,ns,k,0,len(cuts)-1)
            if bw is None:
                left.append(M);after[M]+=1
                break
            pf.append((k,bw))
        else:
            digest.update(json.dumps((hex(J),M,pf),separators=(",",":")).encode()+b"\n")
    cnt[bool(orig),bool(left)]+=1
    if left:res.append((hex(J),ss,left))
print("degree-six chamber counts (residual in turn 10, still residual):",sorted(cnt.items()))
print("uncharged mean strata before:",sorted(before.items()),"after:",sorted(after.items()))
print("band proof stats:",dict(stats))
print("remaining examples:",res[:12])
print("exact chamber-aware certificate digest:",digest.hexdigest(),"seconds:",round(time.monotonic()-start,1))
```
