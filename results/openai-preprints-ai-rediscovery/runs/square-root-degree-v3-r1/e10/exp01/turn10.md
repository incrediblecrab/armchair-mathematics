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

# Degree-six chambers with seven active coordinates have a special exact
# oracle: 63 fits, so f(z,x6)=g(z)+x6*h(z), where h is ternary on six
# bits, supp(hat h) is in J=K>>64, and g is an arbitrary sign off the
# nonzero domain of h and zero on it. Split by the actual mean M/64 of h.
# For fixed h the optimal lower-six objective is precisely
#     (1/64) sum_{z:h(z)=0} |sum_{i<6} r_i z_i|.
# This separates the dictator vertex from nearby nondictators.
V=np.array([[(s>>i).bit_count() for i in range(7)] for s in range(128)])
dn=[sum(1<<int(t) for t in np.flatnonzero(np.all(V<=v,axis=1))) for v in V]
up=[sum(1<<t for t in range(128) if dn[t]>>s&1) for s in range(128)]
def walk(pool,K):
    yield K
    while pool:
        b=pool&-pool;s=b.bit_length()-1;pool^=b
        yield from walk(pool&~up[s],K|dn[s])
def ints(xs):
    fs=[Fraction(float(x)).limit_denominator(10000) for x in xs]
    d=math.lcm(*(x.denominator for x in fs))
    return np.array([x.numerator*(d//x.denominator) for x in fs],dtype=np.int64)
base=dn[63]|dn[64]
rows=[]
for K in walk(((1<<127)-1)&~base,base):
    ms=tuple(s for s in range(128) if up[s]&K==1<<s)
    ns=[s for s in range(128) if dn[s]&~K==1<<s]
    H=(V[ns,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),method="highs-ds",options={"threads":1})
    if lp.success:
        z=ints(lp.x)
        assert min(z)>=0 and min(H@z)>0
        rows.append((K,tuple(s-64 for s in ms if s>=64)))
assert len(rows)==1111

n=6
rays=[tuple(int(i>=j) for i in range(n)) for j in range(n)]
index={r:i for i,r in enumerate(rays)}
tight=[63^(1<<j) for j in range(n)]
cones=[tuple(range(n))]
for s in range(32):
    v=[1-2*(s>>i&1) for i in range(n)]
    level=[sum(a*b for a,b in zip(r,v)) for r in rays]
    for i,x in enumerate(level):
        if not x:tight[i]|=1<<(n+s)
    nxt=[]
    for C in cones:
        p=[i for i in C if level[i]>0];q=[i for i in C if level[i]<0]
        if not p or not q:
            nxt.append(C);continue
        middle=[i for i in C if not level[i]]
        for i in p:
            for j in q:
                eq=tight[i]&tight[j]
                if any(k not in (i,j) and tight[k]&eq==eq for k in C):continue
                t=tuple(level[i]*b-level[j]*a for a,b in zip(rays[i],rays[j]))
                g=math.gcd(*t);t=tuple(a//g for a in t)
                k=index.get(t)
                if k is None:
                    k=len(rays);index[t]=k;rays.append(t);tight.append(eq|1<<(n+s))
                middle.append(k)
        nxt.extend([tuple(sorted(set(p+middle))),tuple(sorted(set(q+middle)))])
    cones=nxt
assert len(cones)==21
R=np.array(rays,dtype=np.int64)
L=np.abs(R@(1-2*((np.arange(64)[:,None]>>np.arange(6))&1)).T)
def project(x,B):
    return sum(((x>>i)&1)<<k for k,i in enumerate(B))
def embed(x,B):
    return sum(((x>>k)&1)<<i for k,i in enumerate(B))

# Retain three active lower bits (or all if fewer), fix the other active
# bits. h ignores every inactive bit; integrate those out in the loss L,
# not in the local Boolean oracle. Enforce all local Walsh zeros together
# with the GLOBAL prescribed mean by an exact max-plus join of the fibers.
@lru_cache(None)
def options(k,J):
    N=1<<k
    w=np.array([[1-2*((s&x).bit_count()%2) for s in range(N)] for x in range(N)])
    T=((np.arange(3**N)[:,None]//(3**np.arange(N)))%3)-1
    Z=T@w
    legal=(((Z!=0)@(1<<np.arange(N)))&~J)==0
    domains=(T!=0)@(1<<np.arange(N))
    out=[]
    for u in range(-N,N+1):
        p=np.unique(domains[legal&(Z[:,0]==u)])
        if len(p):
            out.append((u,((p[:,None]>>np.arange(N))&1).astype(np.int32)))
    return out

bad=-1000000
@lru_cache(None)
def profile(m,B,J):
    N=1<<len(B); other=tuple(i for i in range(m) if i not in B)
    nf=1<<len(other);mult=1<<(6-m)
    A=np.zeros((nf,len(R),N),dtype=np.int32)
    for x in range(64):
        A[project(x,other),:,project(x,B)]+=L[:,x]
    opt=options(len(B),J)
    dp={0:np.zeros(len(R),dtype=np.int32)}
    for a in A:
        value=[(u,a.sum(1)-(a@P.T).min(1)) for u,P in opt]
        nd={}
        for i,p in dp.items():
            for j,v in value:
                h=i+j
                if h in nd:np.maximum(nd[h],p+v,out=nd[h])
                else:nd[h]=p+v
        dp=nd
    bound=np.full((65,len(R)),bad,dtype=np.int64)
    for u,p in dp.items():
        if u>=0:bound[u*mult]=p
    return bound

pairs=[[(i,j) for k,i in enumerate(C) for j in C[k:]] for C in cones]
I,T=np.array([p for block in pairs for p in block]).T
starts=np.cumsum([0]+[len(block) for block in pairs[:-1]])
COST=((np.arange(64)[:,None]>>np.arange(6))&1)@(R[I]*R[T]).T

# For a heavy mask 64+S use it with probability a/b, and 63 otherwise.
# Cauchy first separates the high coordinate at known mean M/64:
# lower_gain^2 <= (1-(M/64)^2/(a/b))*sum_i q_i*r_i^2 suffices.
# Test the lower-six comparison on all pairs of generating rays of a
# cone, not only its diagonals. Everything in the comparison is integral.
@lru_cache(None)
def ratios(M):
    p=Fraction(M,64)
    alts={Fraction(a,b) for b in range(1,15) for a in range(1,b+1)}
    alts|={p,(1+p)/2,p*p,(p+p*p)/2}
    return sorted((t.numerator,t.denominator) for t in alts if t>=p*p)
def certify(h,M,ss):
    if M in (0,64):return [(63 if M==0 else 64,0,1,(1<<21)-1)]
    H=h[I]*h[T]
    assert H.max()<10**7
    done=np.zeros(len(cones),dtype=bool);pf=[]
    p=Fraction(M,64)
    rr=sorted(ratios(M),key=lambda ab:abs(Fraction(*ab)-p))
    for a,b in rr:
        Z=(4096*a-M*M*b)*((b-a)*COST[63]+a*COST[list(ss)])-a*b*H
        # The largest optional denominator is 8192; with the six-bit
        # fan's small coordinates all products are within int64.
        ok=np.minimum.reduceat(Z,starts,axis=1)>=0
        for s,passed in zip(ss,ok):
            hit=passed&~done
            if hit.any():
                pf.append((s+64,a,b,sum(1<<int(c) for c in np.flatnonzero(hit))))
                done|=hit
        if done.all():break
    return pf if done.all() else None

cnt=Counter();miss=Counter();examples=[];digest=hashlib.sha256();npfs=0
for K,ss in rows:
    J=K>>64
    m=sum(J>>(1<<i)&1 for i in range(6))
    h=np.minimum.reduce([profile(m,B,sum(((J>>embed(s,B))&1)<<s for s in range(1<<len(B))))
                         for B in combinations(range(m),min(3,m))])
    # Integer-valued Fourier polynomials of degree e have mean in 2^-e Z:
    # in the 0/1 input basis the polynomial has integer coefficients by
    # finite differences and each degree-k monomial has mean 2^-k.
    e=max(s.bit_count() for s in range(64) if J>>s&1)
    left=[];cert=[]
    for M in range(0,65,1<<(6-e)):
        if h[M,0]==bad:
            assert np.all(h[M]==bad)
            continue
        pf=certify(h[M],M,ss)
        if pf is None:left.append(M)
        else:cert.append((M,pf));npfs+=1
    cnt[m,not left]+=1
    if left:
        miss[len(left)]+=1
        if len(examples)<8:examples.append((hex(J),ss,left))
    digest.update(json.dumps((hex(K),cert,left),separators=(",",":")).encode()+b"\n")
print("lower fan:",len(rays),"rays,",len(cones),"cones; local profiles:",profile.cache_info().currsize)
print("active arity of ternary h : (fully certified, chambers)",
      {m:(cnt[m,True],cnt[m,True]+cnt[m,False]) for m in range(7)})
print("fully certified:",sum(cnt[m,True] for m in range(7)),"of 1111; certified mean strata:",npfs)
print("remaining counts by number of uncharged means:",sorted(miss.items()))
print("first residuals (link ideal, heavy-mask low parts, means /64):",examples)
print("digest:",digest.hexdigest(),"seconds:",round(time.monotonic()-start,1))
```
