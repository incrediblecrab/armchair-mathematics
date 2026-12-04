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
rows=[]
base=dn[63]|dn[64]
for K in walk(((1<<127)-1)&~base,base):
    ms=tuple(s for s in range(128) if up[s]&K==1<<s)
    ns=[s for s in range(128) if dn[s]&~K==1<<s]
    H=(V[ns,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),**opt)
    if lp.success:
        z=[Fraction(float(x)).limit_denominator(10000) for x in lp.x]
        den=math.lcm(*(t.denominator for t in z))
        v=np.array([int(t*den) for t in z])
        assert min(v)>=0 and min(H@v)>0
        rows.append((K>>64,tuple(s-64 for s in ms if s>=64)))
assert len(rows)==1111

rays=[tuple(int(i>=j) for i in range(6)) for j in range(6)]
idx={r:i for i,r in enumerate(rays)}
tight=[63^(1<<j) for j in range(6)];cones=[tuple(range(6))]
for s in range(32):
    v=[1-2*(s>>i&1) for i in range(6)]
    lev=[sum(a*b for a,b in zip(r,v)) for r in rays]
    for i,x in enumerate(lev):
        if not x:tight[i]|=1<<(6+s)
    nxt=[]
    for C in cones:
        p=[i for i in C if lev[i]>0];q=[i for i in C if lev[i]<0]
        if not p or not q:nxt.append(C);continue
        middle=[i for i in C if not lev[i]]
        for i in p:
            for j in q:
                eq=tight[i]&tight[j]
                if any(k not in (i,j) and tight[k]&eq==eq for k in C):continue
                t=tuple(lev[i]*b-lev[j]*a for a,b in zip(rays[i],rays[j]))
                g=math.gcd(*t);t=tuple(a//g for a in t)
                k=idx.get(t)
                if k is None:
                    k=len(rays);idx[t]=k;rays.append(t);tight.append(eq|1<<(6+s))
                middle.append(k)
        nxt.extend([tuple(sorted(set(p+middle))),tuple(sorted(set(q+middle)))])
    cones=nxt
assert (len(rays),len(cones))==(18,21)
R=np.array(rays,dtype=np.int64)
L=np.abs(R@(1-2*((np.arange(64)[:,None]>>np.arange(6))&1)).T)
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
def missing(h,M,ss):
    if min(h)<0:return ()
    h=np.array(h,dtype=np.int64);H=h[I]*h[T]
    done=np.zeros(len(cones),dtype=bool)
    for a,b in ratios(M):
        Z=(4096*a-M*M*b)*((b-a)*COST[63]+a*COST[list(ss)])-a*b*H
        done|=np.any(np.minimum.reduceat(Z,starts,axis=1)>=0,axis=0)
        if done.all():break
    return tuple(np.flatnonzero(~done))

def embed(x,B):return sum(((x>>k)&1)<<i for k,i in enumerate(B))
def proj(x,B):return sum(((x>>i)&1)<<k for k,i in enumerate(B))
@lru_cache(None)
def local(k,J):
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
@lru_cache(None)
def profile(m,B,J):
    N=1<<len(B);other=tuple(i for i in range(m) if i not in B)
    A=np.zeros((1<<len(other),len(R),N),dtype=np.int32)
    for x in range(64):A[proj(x,other),:,proj(x,B)]+=L[:,x]
    opts=local(len(B),J);dp={0:np.zeros(len(R),dtype=np.int32)}
    for a in A:
        value=[(u,a.sum(1)-(a@P.T).min(1)) for u,P in opts];nd={}
        for i,p in dp.items():
            for j,v in value:
                h=i+j
                if h in nd:np.maximum(nd[h],p+v,out=nd[h])
                else:nd[h]=p+v
        dp=nd
    bound=np.full((65,len(R)),-1000000,dtype=np.int64)
    for u,p in dp.items():
        if u>=0:bound[u<<(6-m)]=p
    return bound

# A Walsh dual for the entire ternary h. Unlike a fiber relaxation this
# enforces every forbidden even moment simultaneously. For each antipodal
# pair let k=h(z)+h(-z). Its total contribution to the lower objective
# is <= (2-|k|)*|L(z)|. For any score t(z)=sum_s y_s chi_s(z),
# (2-|k|)*|L(z)|+k*t(z) <= 2*max(|L(z)|,|t(z)|).
# A score may use forbidden even masks and any prescribed even moments.
# Rounding its coefficients arbitrarily still gives a valid certificate.
W=np.array([[1-2*((s&x).bit_count()%2) for s in range(64)] for x in range(32)],dtype=np.int64)
even=sum(1<<s for s in range(1,64) if s.bit_count()%2==0)
dualhash=hashlib.sha256()
@lru_cache(None)
def matrix(F,extra):
    cols=[0]+list(extra)+[s for s in range(1,64) if F>>s&1]
    A=W[:,cols]
    return A,np.vstack((np.c_[A,-np.eye(32)],np.c_[-A,-np.eye(32)]))
@lru_cache(maxsize=150000)
def raydual(F,M,j,extra=(),values=()):
    A,ub=matrix(F,extra)
    mu=np.zeros(A.shape[1],dtype=np.int64);mu[:1+len(extra)]=(M,)+values
    w=L[j,:32]
    lp=linprog(np.r_[-mu,2*np.ones(32)],A_ub=ub,b_ub=np.zeros(64),
               bounds=[(-256,256)]*len(mu)+[(int(a),None) for a in w],**opt)
    assert lp.success
    scale=1<<18
    y=np.rint(scale*lp.x[:len(mu)]).astype(np.int64)
    numerator=int(2*np.maximum(scale*w,np.abs(A@y)).sum()-mu@y)
    bound=numerator//scale
    dualhash.update(json.dumps((hex(F),M,j,extra,values,y.tolist(),bound),
                              separators=(",",":")).encode()+b"\n")
    return bound

def refine(h,M,ss,F,extra=(),values=()):
    h=list(map(int,h))
    for j in sorted({i for c in missing(tuple(h),M,ss) for i in cones[c]}):
        h[j]=min(h[j],raydual(F,M,j,extra,values))
        if h[j]<0:break
    return tuple(h)

# Exact moment branching. For a supported s, write h in the 0/1 Newton
# basis. Its coefficients are integers and vanish outside J (a downset).
# Each monomial T containing s contributes an integer multiple of 2^-|T|
# to hat h(s). Thus 64*hat h(s) is divisible by 2^(6-max_{T>=s}|T|).
# Its absolute value is <=64-M by applying |E[(1-h)chi_s]|<=E[1-h].
cnt=Counter();before=Counter();after=Counter();tail=[];proofhash=hashlib.sha256()
for J,ss in rows:
    m=sum(J>>(1<<i)&1 for i in range(6))
    H=np.minimum.reduce([profile(m,B,sum(((J>>embed(s,B))&1)<<s for s in range(1<<len(B))))
                         for B in combinations(range(m),min(3,m))])
    supp=[s for s in range(64) if J>>s&1]
    deg=max(s.bit_count() for s in supp)
    gran={s:1<<(6-max(t.bit_count() for t in supp if t&s==s)) for s in supp if (1<<s)&even}
    F=even&~J;rem=[]
    for M in (20,32,36,40):
        if M%(1<<(6-deg)) or not missing(tuple(H[M]),M,ss):continue
        before[M]+=1
        h=refine(H[M],M,ss,F)
        if not missing(h,M,ss):
            cnt["unbranched"]+=1
            continue
        ranked=sorted(gran,key=lambda s:(-gran[s],-s))
        for s in ranked[:4]:
            g=gran[s];b=(64-M)//g
            if b>4:continue
            children=[]
            for a in sorted(range(-b,b+1),key=lambda a:(abs(a),a)):
                child=refine(h,M,ss,F,(s,),(a*g,))
                if missing(child,M,ss):break
                children.append((a*g,child))
            else:
                cnt["one exact moment"]+=1
                proofhash.update(json.dumps((hex(J),M,s,children)).encode()+b"\n")
                break
        else:
            cnt["unresolved"]+=1;after[M]+=1;rem.append(M)
    if rem:tail.append((hex(J),ss,rem))
print("Only means left by turn 11 are tested; incident counts start from turn 10, not turn 11.")
print("input strata:",sorted(before.items()),"outcomes:",dict(cnt),"remaining:",sorted(after.items()))
print("residual chambers in these four means:",len(tail),"first ten:",tail[:10])
print("exact Walsh duals:",raydual.cache_info().misses,"digest:",dualhash.hexdigest())
print("branch digest:",proofhash.hexdigest(),"seconds:",round(time.monotonic()-start,1))
```
