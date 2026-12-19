```python
from functools import lru_cache
from math import isqrt
import numpy as np

# Reduce the size and precision of the all-width certificate, without
# changing the five-layer relaxation. For the unbounded band w>a^2,
# the aggregate saving per layer is at least (32*a*sqrt(3)-16)/75.
def verify(bands, K, exact=False, S=1000):
    a = isqrt(bands[-1][0]-1)
    big = bands[-1][0] if not exact else 10**6
    inf = 3*big+1 if not exact else K+3
    if not exact:
        assert a*a+1 == big and all(x==y or x-2>=K for x,y in bands)
    save = (isqrt(3*(32*a)**2)-16)//75
    bad = -10**13
    alph = {t:bands for t in "FMPU"}
    alph.update(Z=[(0,0)], R=[(1,1)], T=[(1,1)]+bands)
    def shape(ts): return tuple(len(alph[t]) for t in ts)

    @lru_cache(None)
    def G(d):
        return np.array([0 if h<=d else
            S+(S*d-isqrt(4*S*S*d*h)+h-1)//h for h in range(inf)]+[S],
            dtype=np.int64)

    def slots(t,a,b,c):
        if t=="Z": return (0,0,0)
        return a-(t in "MP")*(b==2), (b-1)*(1-(t=="M")*(b==2)), c-(t in "FM")

    def cap(t,a,b,c):
        if t=="Z": return 0
        z=sum(slots(t,a,b,c))
        if exact: return np.minimum(K+2,z)
        return np.where((a==big)|(b==big)|(c==big),inf,z)

    @lru_cache(None)
    def W(ts):
        out=np.zeros(shape(ts),dtype=np.int64)
        t=ts[2]
        if t=="Z": return out
        def grid(i,col):
            return np.array([p[col] for p in alph[ts[i]]],dtype=np.int64).reshape(
                (1,)*(i-1)+(-1,)+(1,)*(4-i))
        b,c,d,e=[grid(i,1) for i in range(1,5)]
        lc=grid(2,0)
        I,J=cap(t,b,c,d),cap(ts[3],c,d,e)
        if t=="R":
            for j,(l,_) in enumerate(alph[ts[3]]):
                out[:,:,:,j:j+1,:]=G(l)[J[:,:,j:j+1,:]]
            return out
        A,B,C=slots(t,b,c,d)
        u=0 if t=="T" else 1 if ts[3]=="T" else 2
        base=1 if t=="T" else 2
        for ai,(_,aa) in enumerate(alph[ts[0]]):
            H=cap(ts[1],aa,b,c)
            top=np.maximum(H,np.maximum(np.where(B>0,I,0),np.where(C>0,J,0)))
            def opt(send):
                h=[H,I,J]
                v=[A-1,B,C-send]
                assert all(np.all(x>=0) for x in v)
                for i,j in ((0,1),(1,2),(0,1)):
                    swap=h[i]<h[j]
                    v[i],v[j]=np.where(swap,v[j],v[i]),np.where(swap,v[i],v[j])
                    h[i],h[j]=np.maximum(h[i],h[j]),np.minimum(h[i],h[j])
                ans=np.where(I>=9,G(9)[top],0)
                for deg in range(2,min(8,K+2 if exact else 8)+1):
                    rem=deg-1-send
                    num=G(deg)[H]+send*G(deg)[J]
                    for hv,count in zip(h,v):
                        take=np.minimum(rem,count)
                        num=num+take*G(deg)[hv]
                        rem=rem-take
                    ans=np.maximum(ans,np.where((rem==0)&(deg<=I),
                                               (num+deg-1)//deg,0))
                return ans
            low=np.maximum(G(1)[H],opt(0))
            high=opt(1) if u else 0
            out[ai]=np.where(c==big,(base-save)*S,
                             base*S-u*(S-high)-(lc-u)*(S-low))
        return out

    def append(h,t,vs):
        w=W(h+t)
        out=[]
        for j in range(K+1):
            y=np.full(shape(h[1:]+t),bad,dtype=np.int64)
            for i,(l,_) in enumerate(alph[t]):
                ex=0 if t=="Z" else l-(1 if t=="T" else 2)
                if not exact or ex<=j: y[...,i]=vs[max(0,j-ex)][...,i]
            out.append(np.max(np.where(y==bad,bad,y+w),axis=-1))
        return out

    @lru_cache(None)
    def finish(h,s):
        if not s:
            return [np.full(shape(h),0 if j==0 else bad,dtype=np.int64)
                    for j in range(K+1)]
        return append(h,s[0],finish(h[1:]+s[0],s[1:]))
    def join(x,y): return [np.maximum(i,j) for i,j in zip(x,y)]
    E=finish("MMMM","PTZZ")
    V=E
    for it in range(1,26):
        T=join(E,append("MMMM","M",V))
        if all(np.array_equal(x,y) for x,y in zip(T,V)): break
        V=T
    else:
        print("no closure:",bands,flush=True)
        return
    def pref(h):
        if h=="MMMM": return V
        return join(finish(h,"PTZZ"),append(h,"M",pref(h[1:]+"M")))
    h="ZZZR"
    result=join(join(finish(h,"TZZ"),finish(h,"UTZZ")),append(h,"F",pref("ZZRF")))
    print("bands",bands,"aggregate saving",save if not exact else None,
          "fixed point iteration",it,"budget",("exact" if exact else "at least"),K,
          "Q-k upper bound",f"{int(result[K].item())}/{S}",flush=True)

for k in (1,2):
    verify([(i,i) for i in range(2,k+3)],k,True)
for a in (16,32,64):
    bands=[(2,2),(3,3),(4,4),(5,5),(6,8),(9,16)]
    j=16
    while j<a*a:
        bands.append((j+1,2*j))
        j*=2
    bands.append((j+1,j+1))
    verify(bands,3)
```
