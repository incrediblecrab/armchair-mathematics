```python
from functools import lru_cache
from math import isqrt
import numpy as np

# Improve the saving for B={i:w_i>=4097}. Set x_i=sqrt(w_i),
# y_i=max_{|i-j|<=2} sqrt(w_j), and a=64. Each maximizing j is in B.
# sum_B(y_i-a) <= 5 sum_B(x_i-a). If mean_B(x)=t, Cauchy gives
# mean_B(x_i^2/y_i) >= t^2/(5t-4a) >= 16a/25, by (5t-8a)^2>=0.
# Each vertex saves >= (1.99/sqrt(3))/y_i since its neighbors have
# degree <=3*y_i^2. Together these layers save >47 per layer on average.
assert (199*16*64)**2 > 3*(100*25*47)**2
P=10000
S=P*P
INF=12292
bands=[(i,i) for i in range(2,11)]+[(11,16)]
bands += [(i+1,2*i) for i in (16,32,64,128,256,512,1024,2048)]
bands.append((4097,4097))
alpha={t:bands for t in "FMPU"}
alpha.update(Z=[(0,0)],R=[(1,1)],T=[(1,1)]+bands)

@lru_cache(None)
def g(d):
    return np.array([(P-isqrt(d*S//h))**2 if h>d else 0
                     for h in range(INF)]+[S],dtype=np.int64)

def slots(t,a,b,c):
    if t=="Z": return 0,0,0
    return (a-(b==2)*(t in "MP"), (b-1)*(1-(b==2)*(t=="M")),
            c-(t in "FM"))

@lru_cache(None)
def weight(ts):
    shape=tuple(len(alpha[t]) for t in ts)
    def grid(i,col):
        return np.array([s[col] for s in alpha[ts[i]]],dtype=np.int32).reshape(
            (1,)*i+(-1,)+(1,)*(4-i))
    a,b,c,d,e=[grid(i,1) for i in range(5)]
    lo=grid(2,0)
    if ts[2]=="Z": return np.zeros(shape,dtype=np.int64)
    def cap(t,a,b,c):
        if t=="Z": return 0
        return np.where((a==4097)|(b==4097)|(c==4097),INF,sum(slots(t,a,b,c)))
    H,I,J=cap(ts[1],a,b,c),cap(ts[2],b,c,d),cap(ts[3],c,d,e)
    t=ts[2]
    if t=="R":
        w=np.empty(shape,dtype=np.int64)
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
        before=[sum(np.where((h>hs[j])|((h==hs[j])&(i<j)),avail[i],0)
                    for i,h in enumerate(hs) if i!=j) for j in range(3)]
        ans=np.where(I>8,g(9)[capmax],0)
        for deg in range(2,9):
            m=deg-1-send
            num=sum((r+np.minimum(v,np.maximum(0,m-p)))*g(deg)[h]
                    for r,v,p,h in zip(req,avail,before,hs))
            ans=np.maximum(ans,np.where(deg<=I,(num+deg-1)//deg,0))
        return ans
    low=np.maximum(g(1)[H],opt(0))
    high=opt(1) if u else 0
    w=base*S-u*(S-high)-(lo-u)*(S-low)
    return np.broadcast_to(np.where(c==4097,(base-47)*S,w),shape).copy()

start=("ZZZR",np.zeros((1,1,1,1),dtype=np.int64),
       np.full((1,1,1,1),-10**15,dtype=np.int64))
def step(st,v):
    hist,av,sv=st
    w=weight(hist+v)
    a=(av[...,None]+w).max(axis=0)
    b=(sv[...,None]+w).max(axis=0)
    b=np.where(np.array([lo>=11 for lo,hi in alpha[v]]),a,b)
    return hist[1:]+v,a,b
def walk(st,tail):
    for t in tail: st=step(st,t)
    return st
def vals(st): return tuple(int(q.max()) for q in st[1:])

# Trace the unconstrained maximum for a fixed number of middle layers.
def diagnose(m):
    ts="ZZZRF"+"M"*m+"PTZZ"
    av=start[1]
    bp=[]
    for i in range(4,len(ts)):
        w=weight(ts[i-4:i+1])
        q=av[...,None]+w
        bp.append(q.argmax(axis=0).astype(np.uint8))
        av=q.max(axis=0)
    ix=list(np.unravel_index(av.argmax(),av.shape))
    for ar in reversed(bp): ix.insert(0,int(ar[tuple(ix[:4])]))
    print("diagnostic m",m,"score",int(av.max()),"layer bands and numerator contributions",
          [(alpha[ts[i]][ix[i]],int(weight(ts[i-2:i+3])[tuple(ix[i-2:i+3])]))
           for i in range(3,len(ts)-2)],flush=True)

best=np.maximum(vals(walk(start,"TZZ")),vals(walk(start,"UTZZ")))
st=step(start,"F")
for m in range(51):
    out=vals(walk(st,"PTZZ"))
    best=np.maximum(best,out)
    if m in (5,10,20,50):
        print("middle layers",m,"maxima",out,flush=True)
        if out[0]>S//2: diagnose(m)
    nxt=step(st,"M")
    if nxt[0]==st[0] and all(np.all(x<=y) for x,y in zip(nxt[1:],st[1:])):
        print("closure certified at",m,flush=True)
        break
    st=nxt
else:
    print("no closure")
print("global upper numerators (all, width>=11)",best.tolist(),"denominator",S)
```
