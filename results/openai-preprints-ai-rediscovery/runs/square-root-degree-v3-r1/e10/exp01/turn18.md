```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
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
def masks(J):
    return [s for s in range(32) if J>>s&1]
base=dn[31]|dn[64]
rows=[]
for K in walk(((1<<128)-1)&~(up[63]|up[96]|base),base):
    ms=tuple(s for s in range(128) if up[s]&K==1<<s)
    ns=[s for s in range(128) if dn[s]&~K==1<<s]
    H=(V[ns,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),**opt)
    if lp.success:
        z=[Fraction(float(x)).limit_denominator(10000) for x in lp.x]
        den=math.lcm(*(t.denominator for t in z))
        v=np.array([int(t*den) for t in z])
        assert min(v)>=0 and min(H@v)>0
        rows.append((K,(K>>32)&0xffffffff,(K>>64)&0xffffffff))
assert len(rows)==4236

# In this entire stratum f=g(z)+x5*u(z)+x6*v(z), z on five bits;
# exactly one ternary channel is nonzero at each point. The low part
# g has no spectral constraints. For lower weights in a threshold cone
# we bound 32*gain_low by sum |L(z)| minus a certified occupation loss.
rays=[tuple(int(i>=j) for i in range(5)) for j in range(5)]
idx={r:i for i,r in enumerate(rays)}
tight=[31^(1<<j) for j in range(5)];cones=[tuple(range(5))]
for s in range(16):
    v=[1-2*(s>>i&1) for i in range(5)]
    lev=[sum(a*b for a,b in zip(r,v)) for r in rays]
    for i,x in enumerate(lev):
        if not x:tight[i]|=1<<(5+s)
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
                    k=len(rays);idx[t]=k;rays.append(t);tight.append(eq|1<<(5+s))
                middle.append(k)
        nxt.extend([tuple(sorted(set(p+middle))),tuple(sorted(set(q+middle)))])
    cones=nxt
assert len(cones)==7
R=np.array(rays,dtype=np.int64)
W=np.array([[1-2*((s&x).bit_count()%2) for s in range(32)] for x in range(32)],dtype=np.int64)
L=np.abs(R@W[:,[1,2,4,8,16]].T)
total=L.sum(1)
pairs=[[(i,j) for k,i in enumerate(C) for j in C[k:]] for C in cones]
I,T=np.array([p for block in pairs for p in block]).T
starts=np.cumsum([0]+[len(block) for block in pairs[:-1]])
COST=((np.arange(32)[:,None]>>np.arange(5))&1)@(R[I]*R[T]).T

# For each single link J and prescribed mean M/32 bound the loss
# sum |t(z)| |L(z)|. When <=3 coordinates are relevant, solve exactly.
# Otherwise use even Walsh moments and check integer-scaled duals:
# loss >= M*y0 - 2*sum_{antipodal reps} (|score|-|L|)_+.
dualhash=hashlib.sha256()
@lru_cache(None)
def ternary(n):
    N=1<<n
    t=((np.arange(3**N)[:,None]//(3**np.arange(N)))%3-1).astype(np.int16)
    z=t@W[:N,:N]
    return np.abs(t),z[:,0],(z!=0)@(1<<np.arange(N))
@lru_cache(None)
def small(J,M):
    n=sum(J>>(1<<i)&1 for i in range(5));N=1<<n;rep=32//N
    g,mu,sp=ternary(n)
    ok=(mu*rep==M)&((sp&~J)==0)
    if not ok.any():return np.full(len(R),100000,dtype=np.int64)
    w=L.reshape(len(R),rep,N).sum(1)
    return (np.unique(g[ok],axis=0)@w.T).min(0)
@lru_cache(None)
def relaxed(F,M):
    A=W[:16,[0]+[s for s in range(1,32) if F>>s&1]]
    ub=np.vstack((np.c_[A,-np.eye(16)],np.c_[-A,-np.eye(16)]))
    obj=np.r_[-M,np.zeros(A.shape[1]-1),2*np.ones(16)]
    ans=[]
    for j,w in enumerate(L[:,:16]):
        lp=linprog(obj,A_ub=ub,b_ub=np.r_[w,w],
                   bounds=[(-128,128)]*A.shape[1]+[(0,None)]*16,**opt)
        assert lp.success
        d=1<<16;y=np.rint(d*lp.x[:A.shape[1]]).astype(np.int64)
        val=int(M*y[0]-2*np.maximum(0,np.abs(A@y)-d*w).sum())
        ans.append(-((-val)//d))
        dualhash.update(json.dumps((F,M,j,y.tolist(),ans[-1])).encode()+b"\n")
    return np.array(ans,dtype=np.int64)
even=sum(1<<s for s in range(1,32) if s.bit_count()%2==0)
@lru_cache(None)
def loss(J,M):
    if sum(J>>(1<<i)&1 for i in range(5))<=3:return small(J,M)
    return relaxed(even&~J,M)
@lru_cache(None)
def info(J):
    legal=masks(J)
    return (1<<(5-max(s.bit_count() for s in legal)),
            tuple(s for s in legal if up[s]&J==1<<s))
@lru_cache(None)
def ratios(M):
    p=Fraction(M,32)
    alts={Fraction(a,b) for b in range(1,13) for a in range(1,b+1)}
    alts|={p,(1+p)/2,p*p,(p+p*p)/2}
    return tuple((t.numerator,t.denominator) for t in sorted(alts,key=lambda t:(abs(t-p),t))
                 if t>=p*p)

# For fixed positive M_u,M_v combine the two heavy coordinates into
# the virtual weight (M_u*r5+M_v*r6)/M, M=M_u+M_v. A heavy mask
# chosen in these proportions pays at least the square of this weight
# by Jensen. The remaining proof is a two-way split with mask 31.
# Both u+v and u-v are ternary because their domains are disjoint.
# The former has mean M/32 and lies in the larger link J_u.
def certify(h,mu,mv,S,U):
    M=mu+mv
    if np.min(h)<0:return ("infeasible",)
    if M==32:
        assert max(h)==0
        return ("only heavy",)
    HH=h[I]*h[T]
    C=(mu*COST[list(S),None,:]+mv*COST[np.array(U)[None,:],:]).reshape(-1,len(T))
    done=np.zeros(len(cones),dtype=bool);pf=[]
    for a,b in ratios(M):
        Z=(1024*a-M*M*b)*((b-a)*M*COST[31]+a*C)-a*b*M*HH
        ok=np.minimum.reduceat(Z,starts,axis=1)>=0
        for g in np.flatnonzero(np.any(ok&~done,axis=1)):
            hit=ok[g]&~done
            if hit.any():
                pf.append((a,b,S[g//len(U)],U[g%len(U)],sum(1<<int(k) for k in np.flatnonzero(hit))))
                done|=hit
        if done.all():return pf
    return None

cnt=Counter();hist=Counter();res=[];pfhash=hashlib.sha256();means=Counter()
for K,J,B in rows:
    gu,S=info(J);gv,U=info(B);left=[];proof=[]
    for mu in range(gu,33,gu):
        for mv in range(gv,33-mu,gv):
            M=mu+mv
            h=total-np.maximum(loss(J,mu)+loss(B,mv),loss(J,M))
            c=certify(h,mu,mv,S,U)
            if c is None:
                left.append((mu,mv));means[mu,mv]+=1
            else:proof.append((mu,mv,c))
    cnt[not left]+=1;hist[len(left)]+=1
    if left:res.append((hex(J),hex(B),left))
    pfhash.update(json.dumps((hex(K),proof,left),separators=(",",":")).encode()+b"\n")
print("seven-active degree-five, forbidden heavy pair: fully certified",cnt[True],"of",len(rows))
print("unresolved chambers:",cnt[False],"unresolved mean pairs:",sum(means.values()))
print("residual-size histogram:",sorted(hist.items()),"most common mean pairs:",means.most_common(12))
print("first residuals (two links, remaining means /32):",res[:5])
print("five-bit fan:",len(rays),"rays;",len(cones),"cones; exact local loss problems:",small.cache_info().currsize)
print("Walsh-dual digest:",dualhash.hexdigest(),"coverage digest:",pfhash.hexdigest(),
      "seconds:",round(time.monotonic()-start,1))
```
