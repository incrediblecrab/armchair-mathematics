```python
from math import isqrt
from collections import defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np

n,p = 8266,4133
B = [1]
for k in range(1,p):
    B.append(-B[-1]*(n-k+1)//k)
bands = [(q,n%q,min(q,p)) for q in range(n//3+1,n) if q!=p
         and all(q%i for i in range(2,isqrt(q)+1))]
zero = np.zeros(p,dtype=bool)
zero[:304] = True
zero[3989:] = True

U = np.uint64
one = sum(1<<(16*j) for j in range(4))
high = U(one<<15)
odd = U((65535<<16)|(65535<<48))
lane = U(65535)
def pack(a):
    return U(sum(int(v)<<(16*j) for j,v in enumerate(a)))
def add(x,y,q):
    s=x+y
    return s-(((s+U((32768-q)*one))&high)>>U(15))*U(q)
def target(x,q):
    a,b=x&lane,(x>>U(32))&lane
    return (x&odd)|np.where(a,U(q)-a,U(0))|(np.where(b,U(q)-b,U(0))<<U(32))
def neg(x,q):
    return pack([(-((int(x)>>(16*j))&65535))%q for j in range(4)])
def col(q,k):
    return pack([(B[k]%q)*pow(k-p,j,q)%q for j in range(4)])
def sums(cc,q):
    x=np.empty(1<<len(cc),dtype=U)
    x[0]=0
    for j,c in enumerate(cc):
        x[1<<j:2<<j]=add(x[:1<<j],c,q)
    return x
def matches(x,z):
    a=np.searchsorted(x,z)
    i=np.flatnonzero(x[np.minimum(a,len(x)-1)]==z)
    for k,end in zip(i,np.searchsorted(x,z[i],side="right")):
        for j in range(a[k],end):
            yield j,k

def stream_zero(cc,q):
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
        s=np.argsort(x)
        x,masks=x[s],masks[s]
        for a,b in matches(x,target(x,q)):
            yield int(masks[a]),int(masks[b])
        seen+=len(x)
    assert seen==1<<m

# R is the complete relation on all previously touched, not-forced-zero
# pairs. Store masks at global bit position k, including both orientations.
R={(0,0)}
active=set()
done=set()
steps=[]
tic=monotonic()
stable=(303,144,0)
while monotonic()-tic < 205:
    free=np.flatnonzero(~zero)
    if not len(free) or p-int(free[-1])-1>=835:
        break
    choices=[]
    for q,h,c in bands:
        if q in done:
            continue
        m=int(free.searchsorted(h,side="right")+len(free)-free.searchsorted(c))
        if not 0<m<=28+len(active):
            continue
        old=tuple(k for k in active if k<=h or k>=c)
        fresh=m-len(old)
        if fresh>28:
            continue
        mask=sum(1<<k for k in old)
        pr=len({(l&mask,r&mask) for l,r in R}) if old else 1
        cost=fresh+(pr-1).bit_length()
        if cost<=28 and (pr==1 or fresh<=20):
            choices.append((cost,fresh,q,h,c,old,mask,pr))
    if not choices:
        break
    cost,m,q,h,c,old,mask,pr=min(choices)
    if cost>=27 and monotonic()-tic>175:
        break
    ks=[int(k) for k in free[(free<=h)|(free>=c)] if int(k) not in active]
    assert len(ks)==m
    cc=[col(q,k) for k in ks]
    groups=defaultdict(list)
    for l,r in R:
        groups[l&mask,r&mask].append((l,r))
    @lru_cache(None)
    def fixed(bits):
        z=U(0)
        for k in old:
            if bits>>k&1:
                z=add(z,col(q,k),q)
        return z
    @lru_cache(None)
    def expand(v):
        return sum(1<<k for i,k in enumerate(ks) if v>>i&1)
    if m<=20:
        vals=sums(cc,q)
        order=np.argsort(vals)
        x,y=vals[order],target(vals,q)
    nr=set()
    for (ll,rr),extensions in groups.items():
        d=add(target(fixed(rr),q),neg(fixed(ll),q),q)
        if m>20:
            assert int(d)==0 and len(groups)==1
            it=stream_zero(cc,q)
        else:
            it=((int(order[i]),int(j)) for i,j in matches(x,add(y,d,q)))
        for u,v in it:
            u,v=expand(u),expand(v)
            for l,r in extensions:
                nr.add((l|u,r|v))
    assert (0,0) in nr and nr=={(r,l) for l,r in nr}
    R=nr
    done.add(q)
    occupied=0
    for l,r in R:
        occupied|=l|r
    touched=active|set(ks)
    active={k for k in touched if occupied>>k&1}
    zero[sorted(touched-active)]=True
    steps.append((q,m,pr,len(R),len(touched-active)))
    if len(R)!=1 or cost>=23:
        print("prime, fresh pairs, old projections, joined assignments, new zeros:",
              steps[-1],flush=True)
    if not active:
        f=np.flatnonzero(~zero)
        if len(f):
            stable=(int(f[0])-1,p-int(f[-1])-1,len(steps))
    fixed.cache_clear()
    expand.cache_clear()

f=np.flatnonzero(~zero)
print("steps",len(steps),"primes",[s[0] for s in steps])
print("last all-zero checkpoint (outer radius, center radius, step)",stable)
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
    print("Every folded pair forced zero.")
print("seconds",round(monotonic()-tic,1))
```
