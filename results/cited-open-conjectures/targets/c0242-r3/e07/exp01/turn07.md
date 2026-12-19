```python
from math import isqrt
from time import monotonic
from collections import defaultdict
from functools import lru_cache
import numpy as np

n,p = 8266,4133
zero = np.zeros(p,dtype=bool)
zero[:1320] = True
zero[3491:] = True
B = [1]
for k in range(1,p):
    B.append(-B[-1]*(n-k+1)//k)
bands = [(q,n%q,min(q,p)) for q in range(n//3+1,n) if q!=p
         and all(q%d for d in range(2,isqrt(q)+1))]
U = np.uint64
one = sum(1<<(16*j) for j in range(4))
high = U(one<<15)
lane = U(65535)
def add(x,y,q):
    s=x+y
    return s-(((s+U((32768-q)*one))&high)>>U(15))*U(q)
def pack(row):
    return U(sum(int(v)<<(16*j) for j,v in enumerate(row)))
def col(q,k):
    return pack([(B[k]%q)*pow(k-p,j,q)%q for j in (0,2,1,3)])
def neg(x,q):
    return pack([(-((int(x)>>(16*j))&65535))%q for j in range(4)])
def target(x,q):
    a,b=x&lane,(x>>U(16))&lane
    return ((x&U(0xffffffff00000000))|np.where(a,U(q)-a,U(0))
            |(np.where(b,U(q)-b,U(0))<<U(16)))
def sums(cc,q):
    x=np.empty(1<<len(cc),dtype=U)
    x[0]=0
    for i,c in enumerate(cc):
        x[1<<i:2<<i]=add(x[:1<<i],c,q)
    return x
def matches(x,z):
    a=np.searchsorted(x,z)
    i=np.flatnonzero(x[np.minimum(a,len(x)-1)]==z)
    for k,end in zip(i,np.searchsorted(x,z[i],side="right")):
        for j in range(a[k],end):
            yield j,k
def stream(cc,q):
    m=len(cc)
    cut=m//2
    low,hi=sums(cc[:cut],q),sums(cc[cut:],q)
    perm=np.argsort(hi)
    sv=(hi[perm]>>U(48)).astype(np.int32)
    order=np.tile(perm,2)
    sv=np.concatenate((sv,sv+q))
    base=(low>>U(48)).astype(np.int32)
    width=max(1,(q<<18)//(1<<m))
    seen=0
    # In each cubic-coordinate bucket most keys have no reflected partner.
    # A reusable hash bitmap rejects those keys before exact all-match lookup.
    bits=22
    table=np.zeros(1<<bits,dtype=bool)
    def hashed(x):
        return ((x*U(11400714819323198485))>>U(64-bits)).astype(np.int32)
    for bot in range(0,q,width):
        top=min(bot+width,q)
        begin=np.searchsorted(sv,bot+q-base)
        end=np.searchsorted(sv,top+q-base)
        count=end-begin
        off=np.cumsum(count)-count
        i=np.repeat(np.arange(len(low)),count)
        j=order[np.arange(len(i))+np.repeat(begin-off,count)]
        x=add(low[i],hi[j],q)
        masks=i|(j<<cut)
        hx=hashed(x)
        table[hx]=True
        t=target(x,q)
        candidates=np.flatnonzero(table[hashed(t)])
        # Membership in a solution is invariant under the involution target.
        # Thus BOTH endpoints of every exact match occur among candidates.
        z=x[candidates]
        s=np.argsort(z)
        for a,b in matches(z[s],t[candidates]):
            yield int(masks[candidates[s[a]]]),int(masks[candidates[b]])
        table[hx]=False
        seen+=len(x)
    assert seen==1<<m

R={(0,0)}
active,done=set(),set()
start=monotonic()
steps=[]
while monotonic()-start<225:
    f=np.flatnonzero(~zero)
    if not len(f) or int(f[-1])<3299:
        break
    choices=[]
    for q,h,c in bands:
        if q in done:
            continue
        m=int(f.searchsorted(h,side="right")+len(f)-f.searchsorted(c))
        if not 0<m<=30+len(active):
            continue
        old=tuple(sorted(k for k in active if k<=h or k>=c))
        m-=len(old)
        if m>30:
            continue
        mask=sum(1<<k for k in old)
        pr=len({(l&mask,r&mask) for l,r in R}) if old else 1
        cost=m+(pr-1).bit_length()
        if (pr==1 and m<=30) or (m<=21 and cost<=31):
            choices.append((cost,m,q,h,c,old,mask,pr))
    if not choices:
        break
    cost,m,q,h,c,old,mask,pr=min(choices)
    if cost>=28 and monotonic()-start>120:
        break
    ks=[int(k) for k in f[(f<=h)|(f>=c)] if int(k) not in active]
    assert len(ks)==m
    cc=[col(q,k) for k in ks]
    groups=defaultdict(list)
    for l,r in R:
        groups[l&mask,r&mask].append((l,r))
    @lru_cache(None)
    def fixed(v):
        z=U(0)
        for k in old:
            if v>>k & 1:
                z=add(z,col(q,k),q)
        return z
    @lru_cache(None)
    def expand(v):
        return sum(1<<k for i,k in enumerate(ks) if v>>i&1)
    if m<=21:
        vals=sums(cc,q)
        order=np.argsort(vals)
        x,y=vals[order],target(vals,q)
        bits=min(25,m+5)
        def fp(z):
            return ((z*U(11400714819323198485))>>U(64-bits)).astype(np.int32)
        bloom=np.zeros(1<<bits,dtype=bool)
        bloom[fp(x)]=True
    nr=set()
    for (ll,rr),extensions in groups.items():
        if ll>rr:
            continue
        d=add(target(fixed(rr),q),neg(fixed(ll),q),q)
        if m>21:
            assert len(groups)==1 and int(d)==0
            it=stream(cc,q)
        else:
            z=add(y,d,q)
            ix=np.flatnonzero(bloom[fp(z)])
            it=((int(order[a]),int(ix[b])) for a,b in matches(x,z[ix]))
        for u,v in it:
            u,v=expand(u),expand(v)
            for l,r in extensions:
                nr.add((l|u,r|v))
                if ll!=rr:
                    nr.add((r|v,l|u))
    assert (0,0) in nr and nr=={(r,l) for l,r in nr}
    R=nr
    done.add(q)
    union=0
    for l,r in R:
        union|=l|r
    touched=active|set(ks)
    active={k for k in touched if union>>k & 1}
    zero[sorted(touched-active)]=True
    steps.append((q,m,pr,len(R),len(touched-active)))
    if m>=21 or pr>1 or len(R)>1:
        print("q, fresh pairs, old projections, full assignments, new zero pairs:",
              *steps[-1],"seconds",round(monotonic()-start,1),flush=True)
    fixed.cache_clear()
    expand.cache_clear()

f=np.flatnonzero(~zero)
print("steps",len(steps),"primes",[s[0] for s in steps])
if len(f):
    a,b=int(f[0])-1,p-int(f[-1])-1
    print("certified radii",a,b,"extra zero pairs",
          (np.flatnonzero(zero[a+1:p-b])+a+1).tolist())
    print("active positions",sorted(active),"assignments",len(R))
    print("next (free pairs, fresh pairs, prime)",sorted(
        (int(f.searchsorted(h,side="right")+len(f)-f.searchsorted(c)),
         int(f.searchsorted(h,side="right")+len(f)-f.searchsorted(c))
         -sum(k<=h or k>=c for k in active),q)
        for q,h,c in bands if q not in done and (f[0]<=h or f[-1]>=c))[:12])
else:
    print("Only the normalized constant remains.")
print("seconds",round(monotonic()-start,1))
```
