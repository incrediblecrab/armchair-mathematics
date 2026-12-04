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
    ns=[s for s in range(128) if dn[s]&~K==1<<s]
    H=(V[ns,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),method="highs-ds",options={"threads":1})
    if lp.success:
        z=[Fraction(float(x)).limit_denominator(10000) for x in lp.x]
        d=math.lcm(*(t.denominator for t in z))
        v=np.array([int(t*d) for t in z])
        assert min(v)>=0 and min(H@v)>0
        rows.append((K>>64,tuple(s-64 for s in ms if s>=64)))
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
def profile(active,B,J):
    N=1<<len(B);other=tuple(i for i in active if i not in B)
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
        if u>=0:bound[u<<(6-len(active))]=p
    return bound
@lru_cache(None)
def old(J):
    active=tuple(i for i in range(6) if J>>(1<<i)&1)
    return np.minimum.reduce([profile(active,B,sum(((J>>embed(s,B))&1)<<s for s in range(1<<len(B))))
                              for B in combinations(active,min(len(active),3))])

pairs=[[(i,j) for k,i in enumerate(C) for j in C[k:]] for C in cones]
I,T=np.array([p for block in pairs for p in block]).T
starts=np.cumsum([0]+[len(block) for block in pairs[:-1]])
COST=((np.arange(64)[:,None]>>np.arange(6))&1)@(R[I]*R[T]).T
@lru_cache(None)
def ratios(M):
    p=Fraction(M,64);alts={Fraction(a,b) for b in range(1,15) for a in range(1,b+1)}
    alts|={p,(1+p)/2,p*p,(p+p*p)/2}
    return [(t.numerator,t.denominator) for t in sorted(alts,key=lambda t:(abs(p-t),t)) if t>=p*p]
@lru_cache(maxsize=60000)
def passed(h,M,ss):
    if h[0]==bad:
        assert max(h)==bad
        return True
    if M in (0,64):return True
    h=np.array(h,dtype=np.int64);H=h[I]*h[T]
    done=np.zeros(len(cones),dtype=bool)
    for a,b in ratios(M):
        Z=(4096*a-M*M*b)*((b-a)*COST[63]+a*COST[list(ss)])-a*b*H
        done|=np.any(np.minimum.reduceat(Z,starts,axis=1)>=0,axis=0)
        if done.all():return True
    return False

# NEW: split on the actual discrete derivative of the ternary channel.
# d=1-h has values 0,1,2; total deficit B=64-M. On the 32 edges
# parallel to i let delta=d(1)-d(0); sum |delta| <= B. Its allowed
# monomials are exactly restricted to the link F. Since F is a downset,
# delta is determined by its values on the lower-ideal interpolation
# nodes x=s in F. Enumerate these nodes in {-2,...,2} and interpolate
# by integer Boolean-lattice Möbius inversion, rejecting invalid values.
@lru_cache(None)
def derivatives(F,B):
    piv=[s for s in range(32) if F>>s&1]
    assert len(piv)<=8 and B<=64
    U=np.array([[sum((-1)**((t^p).bit_count()) for t in piv if (p&t)==p and (t&x)==t)
                 for x in range(32)] for p in piv],dtype=np.int16).reshape(len(piv),32)
    assert np.array_equal(U[:,piv],np.eye(len(piv),dtype=np.int16))
    out=[]
    for j in range(0,5**len(piv),4096):
        vals=((np.arange(j,min(j+4096,5**len(piv)))[:,None]//(5**np.arange(len(piv))))%5-2).astype(np.int16)
        D=vals@U
        A=np.abs(D);mass=A.sum(1)
        keep=(A.max(1)<=2)&(mass>0)&(mass<=B)&((B-mass)%2==0)
        if keep.any():out.append(D[keep].astype(np.int8))
    return np.concatenate(out) if out else np.empty((0,32),dtype=np.int8)

@lru_cache(None)
def nonzero_bounds(i,F,B):
    D=derivatives(F,B)
    others=tuple(j for j in range(6) if j!=i)
    x=[embed(s,others) for s in range(32)]
    w0=L[:,x]; w1=L[:,[s|(1<<i) for s in x]]
    groups={}
    # For delta=0 the baseline is (0,0), upgraded to (1,1) at cost 2.
    # For delta=+1 baseline is (0,1), upgraded to (1,2) at cost 2.
    # For delta=-1 interchange endpoints; |delta|=2 has no upgrade.
    # Every lower objective counts w only at d=1. Hence at most the
    # (B-sum|delta|)/2 largest positive upgrade gains can be added.
    # Separate different derivative masses; do not interpolate between them.
    mass=np.abs(D).sum(1)
    for u in np.unique(mass):
        k=(B-int(u))//2
        mx=np.zeros(len(R),dtype=np.int64)
        A=D[mass==u]
        for j in range(0,len(A),128):
            a=A[j:j+128]
            a0=(a==0);ap=(a==1);am=(a==-1)
            raw=ap@w1.T+am@w0.T
            if k:
                upg=(a0[:,None,:]*(w0+w1)+ap[:,None,:]*(w0-w1)+am[:,None,:]*(w1-w0))
                kk=min(k,32)
                raw+=np.maximum(0,np.partition(upg,32-kk,axis=2)[:,:,32-kk:]).sum(2)
            mx=np.maximum(mx,raw.max(0))
        groups[int(u)]=mx
    return groups

cnt=Counter();before=Counter();after=Counter();res=[];pf=[];reason=Counter()
for J,ss in rows:
    H=old(J)
    deg=max(s.bit_count() for s in range(64) if J>>s&1)
    orig=[];left=[]
    for M in range(0,65,1<<(6-deg)):
        if passed(tuple(H[M]),M,ss):continue
        orig.append(M); B=64-M;before[M]+=1
        for i in reversed(range(6)):
            oth=tuple(j for j in range(6) if j!=i)
            F=sum(((J>>(embed(s,oth)|(1<<i)))&1)<<s for s in range(32))
            if F.bit_count()>8:continue
            Ji=J&sum(1<<s for s in range(64) if not s>>i&1)
            zero=np.minimum(H[M],old(Ji)[M])
            if not passed(tuple(zero),M,ss):continue
            G=nonzero_bounds(i,F,B)
            if all(passed(tuple(np.minimum(H[M],v)),M,ss) for v in G.values()):
                pf.append((hex(J),M,i,sorted(G)))
                reason["forced independent" if not G else "nonzero derivatives also charged"]+=1
                break
        else:left.append(M);after[M]+=1
    cnt[bool(orig),bool(left)]+=1
    if left:res.append((hex(J),ss,left))
print("degree-six chamber counts (had old residual, still residual):",sorted(cnt.items()))
print("uncharged strata by 64*mean BEFORE:",sorted(before.items()))
print("uncharged strata by 64*mean AFTER:",sorted(after.items()))
print("reasons:",dict(reason),"distinct enumerated derivative families:",derivatives.cache_info().currsize)
print("remaining examples (link, maximal heavy low parts, means):",res[:8])
print("derivative-refinement digest:",hashlib.sha256(json.dumps(pf).encode()).hexdigest(),
      "seconds:",round(time.monotonic()-start,1))
```
