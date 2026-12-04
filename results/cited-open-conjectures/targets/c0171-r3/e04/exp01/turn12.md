```python
from functools import lru_cache
from math import isqrt
import numpy as np

# Audit with a deliberately looser local relaxation: after reserving one
# parent and (for a sender) one child, every other edge may use the best
# neighboring degree cap, even if there aren't that many such neighbors.
S = 1000
BIG = 1025
INF = 3*BIG+1
BAD = -10**12
# If y_i^2 is the maximum width within two layers, put x_i=sqrt(w_i).
# Over w_i>=1025, mean(x_i^2/y_i)>=16*32/25. The saving coefficient
# is >= 2/sqrt(3)-1/(3*32), giving >23 saved units per wide layer.
assert (32*32)**2*3 > (75*23+16)**2

@lru_cache(None)
def G(d):
    return np.array([0 if h <= d else
        S+(S*d-isqrt(4*S*S*d*h)+h-1)//h for h in range(INF)] + [S],
        dtype=np.int64)

def audit(K, exact, cut):
    bands = ([(i,i) for i in range(2,K+3)] if exact else
             [(i,i) for i in range(2,11)] + [(11,16)] +
             [(i+1,2*i) for i in (16,32,64,128,256,512)] + [(BIG,BIG)])
    alpha = {t:bands for t in "FMPU"}
    alpha.update(Z=[(0,0)],R=[(1,1)],T=[(1,1)]+bands)
    def shape(s): return tuple(len(alpha[t]) for t in s)
    def slots(t,a,b,c):
        if t=="Z": return 0,0,0
        return (a-int(t in "MP")*(b==2),
                (b-1)*(1-int(t=="M")*(b==2)),
                c-int(t in "FM"))
    def cap(t,a,b,c):
        if t=="Z": return 0
        value=sum(slots(t,a,b,c))
        if exact: return np.minimum(K+2,value)
        return np.where((a==BIG)|(b==BIG)|(c==BIG),INF,value)

    @lru_cache(None)
    def W(s):
        t=s[2]
        if t=="Z": return np.zeros(shape(s),dtype=np.int64)
        def grid(i,col):
            return np.array([p[col] for p in alpha[s[i]]],dtype=np.int64).reshape(
                (1,)*i+(-1,)+(1,)*(4-i))
        a,b,c,d,e=[grid(i,1) for i in range(5)]
        H,I,J=cap(s[1],a,b,c),cap(t,b,c,d),cap(s[3],c,d,e)
        if t=="R":
            root=np.empty(shape(s),dtype=np.int64)
            for i,(l,h) in enumerate(alpha[s[3]]):
                root[:,:,:,i:i+1,:]=G(l)[J[:,:,:,i:i+1,:]]
            return root
        A,B,C=slots(t,b,c,d)
        top=np.maximum(H,np.maximum(np.where(B>0,I,0),np.where(C>0,J,0)))
        u=0 if t=="T" else (1 if s[3]=="T" else 2)
        def nonleaf(send):
            free=np.maximum(np.where(A>1,H,0),
                            np.maximum(np.where(B>0,I,0),np.where(C>send,J,0)))
            val=np.where(I>cut,G(cut+1)[top],0)
            for degree in range(2,cut+1):
                num=G(degree)[H]+send*G(degree)[J]+(degree-1-send)*G(degree)[free]
                val=np.maximum(val,np.where(I>=degree,(num+degree-1)//degree,0))
            return val
        low=np.maximum(G(1)[H],nonleaf(0))
        high=nonleaf(1) if u else 0
        base=1 if t=="T" else 2
        return np.broadcast_to(np.where(c==BIG,(base-23)*S,
            base*S-u*(S-high)-(grid(2,0)-u)*(S-low)),shape(s)).copy()

    def extend(h,t,vs):
        w=W(h+t)
        out=[]
        for j in range(K+1):
            y=np.full(shape(h[1:]+t),BAD,dtype=np.int64)
            for i,(lo,_) in enumerate(alpha[t]):
                ex=0 if t=="Z" else lo-(1 if t=="T" else 2)
                if not exact or ex<=j: y[...,i]=vs[max(0,j-ex)][...,i]
            out.append(np.where(y==BAD,BAD,y+w).max(axis=-1))
        return out
    @lru_cache(None)
    def end(h,s):
        if not s:
            return [np.full(shape(h),0 if j==0 else BAD,dtype=np.int64)
                    for j in range(K+1)]
        return extend(h,s[0],end(h[1:]+s[0],s[1:]))
    def join(x,y): return [np.maximum(a,b) for a,b in zip(x,y)]
    E=end("MMMM","PTZZ")
    V=E
    for it in range(1,21):
        U=join(E,extend("MMMM","M",V))
        if all(np.array_equal(a,b) for a,b in zip(V,U)): break
        V=U
    else:
        print("no closure",K,exact,cut,flush=True)
        return None
    def pref(h):
        if h=="MMMM": return V
        return join(end(h,"PTZZ"),extend(h,"M",pref(h[1:]+"M")))
    h="ZZZR"
    result=join(join(end(h,"TZZ"),end(h,"UTZZ")),extend(h,"F",pref("ZZRF")))
    ans=int(result[K].item())
    print("budget",("=" if exact else ">="),K,"explicit degrees through",cut,
          "bands",len(bands),"closure",it,"upper bound",f"{ans}/{S}",flush=True)
    W.cache_clear()
    end.cache_clear()
    return ans

for K,exact in ((1,True),(2,True),(3,False)):
    for cut in (2,3,5,8):
        result=audit(K,exact,cut)
        if result is not None and result<0: break
```
