```python
from functools import lru_cache
from math import isqrt
import numpy as np

# Maximize Q-k on the same layer templates. Keep the compulsory parent
# and child charges separate even when some nearby widths are unbounded.
P = 10**4
S = P*P
INF = 12292
NEG = -10**15
bands = [(i,i) for i in range(2,11)] + [(11,16)]
bands += [(j+1,2*j) for j in (16,32,64,128,256,512,1024,2048)]
bands += [(4097,4097)]  # unbounded above
alpha = {t:bands for t in "FMPU"}
alpha.update(T=[(1,1)]+bands,R=[(1,1)],Z=[(0,0)])
N = {t:len(v) for t,v in alpha.items()}
K = 8

@lru_cache(None)
def g(d):
    # Upper bound, scaled by S, on d times a charge to one neighbor.
    return np.array([(P-isqrt(d*S//h))**2 if h>d else 0
                     for h in range(INF)] + [S],dtype=np.int64)

def slots(t,a,b,c):
    if t=="Z":
        return 0,0,0
    return (a-(b==2)*(t in "MP"),
            (b-1)*(1-(b==2)*(t=="M")),
            c-(t in "FM"))

@lru_cache(None)
def weights(ts):
    shape=tuple(N[t] for t in ts)
    def grid(i,col):
        return np.array([s[col] for s in alpha[ts[i]]],dtype=np.int32).reshape(
            (1,)*i+(-1,)+(1,)*(4-i))
    a,b,c,d,e=[grid(i,1) for i in range(5)]
    lo=grid(2,0)
    if ts[2]=="Z":
        return np.zeros(shape,dtype=np.int64)
    def cap(t,a,b,c):
        if t=="Z":
            return 0
        return np.where((a==4097)|(b==4097)|(c==4097),INF,sum(slots(t,a,b,c)))
    H,I,J=cap(ts[1],a,b,c),cap(ts[2],b,c,d),cap(ts[3],c,d,e)
    t=ts[2]
    if t=="R":
        w=np.zeros(shape,dtype=np.int64)
        for j,(low,_) in enumerate(alpha[ts[3]]):
            w[:,:,:,j:j+1,:]=g(low)[J[:,:,:,j:j+1,:]]
        return w
    A,B,C=slots(t,b,c,d)
    hs=(H,I,J)
    amounts=(A,B,C)
    capmax=np.maximum(np.maximum(H,np.where(B>0,I,0)),np.where(C>0,J,0))
    u=0 if t=="T" else 1 if ts[3]=="T" else 2
    base=1 if t=="T" else 2

    def opt(send):
        req=(1,0,send)
        avail=[x-y for x,y in zip(amounts,req)]
        # For a fixed degree, greedily take the largest neighbor caps.
        # Ties are settled by group index.
        before=[sum(np.where((h>hs[j])|((h==hs[j])&(i<j)),avail[i],0)
                    for i,h in enumerate(hs) if i!=j) for j in range(3)]
        ans=np.where(I>K,g(K+1)[capmax],0)
        for deg in range(2,K+1):
            m=deg-1-send
            charges=[g(deg)[h] for h in hs]
            num=sum((r+np.minimum(v,np.maximum(0,m-p)))*z
                    for r,v,p,z in zip(req,avail,before,charges))
            ans=np.maximum(ans,np.where(deg<=I,(num+deg-1)//deg,0))
        return ans

    low=np.maximum(g(1)[H],opt(0))
    high=opt(1) if u else 0
    w=base*S-u*(S-high)-(lo-u)*(S-low)
    # This substitution is valid in sum over all unbounded-band layers,
    # by the aggregate 14-per-layer saving in turn 5.
    return np.broadcast_to(np.where(c==4097,(base-14)*S,w),shape).copy()

start=("ZZZR",np.zeros((1,1,1,1),dtype=np.int64),
       np.full((1,1,1,1),NEG,dtype=np.int64))
def step(st,v):
    hist,av,sv=st
    w=weights(hist+v)
    a=(av[...,None]+w).max(axis=0)
    b=(sv[...,None]+w).max(axis=0)
    b=np.where(np.array([lo>=11 for lo,hi in alpha[v]]),a,b)
    return hist[1:]+v,a,b
def walk(st,tail):
    for v in tail:
        st=step(st,v)
    return st
def result(st):
    return int(st[1].max()),int(st[2].max())

best=list(result(walk(start,"TZZ")))
def collect(st):
    for i,x in enumerate(result(st)):
        best[i]=max(best[i],x)
collect(walk(start,"UTZZ"))
st=step(start,"F")
trace=[]
for m in range(41):
    done=walk(st,"PTZZ")
    collect(done)
    trace.append(result(done)[1])
    nxt=step(st,"M")
    if nxt[0]==st[0] and all(np.all(x<=y) for x,y in zip(nxt[1:],st[1:])):
        print("closure certified at",m,"middle layers")
        break
    st=nxt
else:
    print("no closure")
print("wide endpoint maxima by length",trace)
print("global maxima (all, width>=11)",best,"denominator",S)
```
