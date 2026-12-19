```python
from functools import lru_cache
from math import isqrt
import numpy as np

# Independent backward certificate. Small budgets are EXACT; the last
# computation accepts every budget >=3, with no bound on radius or width.
S = 10**6
BIG, INF = 4097, 12292
BAD = -10**14
assert 3*64**2 >= 100**2
assert (199*16*64)**2 > 3*(100*25*47)**2

@lru_cache(None)
def charge(d):
    # Exact ceil(S * (1-sqrt(d/h))^2) for h>d; infinity is a sentinel.
    return np.array([0 if h <= d else
                     S + (S*d-isqrt(4*S*S*d*h)+h-1)//h
                     for h in range(INF)] + [S], dtype=np.int64)

def verify(K, exact):
    dc = K+2 if exact else INF
    bands = ([(i,i) for i in range(2,K+3)] if exact else
             [(i,i) for i in range(2,11)] + [(11,16)] +
             [(i+1,2*i) for i in (16,32,64,128,256,512,1024,2048)] +
             [(BIG,BIG)])
    alpha = {t:bands for t in "FMPU"}
    alpha.update(Z=[(0,0)], R=[(1,1)], T=[(1,1)]+bands)
    def shape(ts):
        return tuple(len(alpha[t]) for t in ts)
    def slots(t,a,b,c):
        if t=="Z": return (0,0,0)
        return (a-int(t in "MP")*(b==2),
                (b-1)*(1-int(t=="M")*(b==2)),
                c-int(t in "FM"))
    def cap(t,a,b,c):
        if t=="Z": return 0
        return np.minimum(dc,np.where((a==BIG)|(b==BIG)|(c==BIG),
                                      INF,sum(slots(t,a,b,c))))

    @lru_cache(None)
    def weight(ts):
        out=np.zeros(shape(ts),dtype=np.int64)
        t=ts[2]
        if t=="Z": return out
        def grid(i,col):
            return np.array([x[col] for x in alpha[ts[i]]],dtype=np.int32).reshape(
                (1,)*(i-1)+(-1,)+(1,)*(4-i))
        b,c,d,e=[grid(i,1) for i in range(1,5)]
        I,J=cap(t,b,c,d),cap(ts[3],c,d,e)
        if t=="R":
            for j,(lower,_) in enumerate(alpha[ts[3]]):
                out[:,:,:,j:j+1,:]=charge(lower)[J[:,:,j:j+1,:]]
            return out
        A,B,C=slots(t,b,c,d)
        lo=grid(2,0)
        u=0 if t=="T" else 1 if ts[3]=="T" else 2
        base=1 if t=="T" else 2
        for ai,(_,a) in enumerate(alpha[ts[0]]):
            H=cap(ts[1],a,b,c)
            maxh=np.maximum(H,np.maximum(np.where(B>0,I,0),np.where(C>0,J,0)))
            def opt(send):
                h=[H,I,J]
                v=[A-1,B,C-send]
                assert all(np.all(x>=0) for x in v)
                for i,j in ((0,1),(1,2),(0,1)):
                    swap=h[i]<h[j]
                    v[i],v[j]=np.where(swap,v[j],v[i]),np.where(swap,v[i],v[j])
                    h[i],h[j]=np.maximum(h[i],h[j]),np.minimum(h[i],h[j])
                ans=np.where(I>=9,charge(9)[maxh],0)
                for deg in range(2,min(8,dc)+1):
                    rem=deg-1-send
                    num=charge(deg)[H]+send*charge(deg)[J]
                    for hv,count in zip(h,v):
                        take=np.minimum(rem,count)
                        num=num+take*charge(deg)[hv]
                        rem=rem-take
                    ans=np.maximum(ans,np.where((rem==0)&(deg<=I),
                                               (num+deg-1)//deg,0))
                return ans
            low=np.maximum(charge(1)[H],opt(0))
            high=opt(1) if u else 0
            out[ai]=np.where(c==BIG,(base-47)*S,
                             base*S-u*(S-high)-(lo-u)*(S-low))
        return out

    def prepend(h,t,after):
        w=weight(h+t)
        out=[]
        for j in range(K+1):
            v=np.full(shape(h[1:]+t),BAD,dtype=np.int64)
            for i,(lo,hi) in enumerate(alpha[t]):
                ex=0 if t=="Z" else lo-(1 if t=="T" else 2)
                if exact and ex>j: continue
                q=max(0,j-ex)
                v[...,i]=after[q][...,i]
            out.append(np.where(v[None,...]==BAD,BAD,w+v[None,...]).max(axis=-1))
        return out

    @lru_cache(None)
    def finish(h,s):
        if not s:
            return [np.full(shape(h),0 if j==0 else BAD,dtype=np.int64)
                    for j in range(K+1)]
        return prepend(h,s[0],finish(h[1:]+s[0],s[1:]))

    def join(x,y):
        return [np.maximum(a,b) for a,b in zip(x,y)]

    end=finish("MMMM","PTZZ")
    val=end
    for it in range(1,101):
        nxt=join(end,prepend("MMMM","M",val))
        if all(np.array_equal(a,b) for a,b in zip(nxt,val)): break
        val=nxt
    else:
        raise AssertionError("backward Bellman closure not certified")

    def prefix(h):
        if h=="MMMM": return val
        return join(finish(h,"PTZZ"),prepend(h,"M",prefix(h[1:]+"M")))
    h="ZZZR"
    opt=join(join(finish(h,"TZZ"),finish(h,"UTZZ")),
             prepend(h,"F",prefix("ZZRF")))
    ans=int(opt[K].item())
    print("k",("=" if exact else ">="),K,"backward fixed point at iteration",it,
          "Q-k <=",f"{ans}/{S}","histories per budget",len(bands)**4,flush=True)
    assert ans<0
    weight.cache_clear()
    finish.cache_clear()

verify(1,True)
verify(2,True)
verify(3,False)
```
