```python
from functools import lru_cache
from itertools import product
from math import isqrt
import numpy as np

# Test all layer widths, using intervals rather than a maximum width.
# The last interval has no upper endpoint. Its score is valid in aggregate:
# for the set B of layers wider than 4096, put M_i=max_{|i-j|<=2} w_j.
# The saving w_i - Q_i is >= 1.99*w_i/sqrt(3*M_i). Moreover
#   w_i/sqrt(M_i) >= (2/5)*sqrt(w_i) - (1/25)*sqrt(M_i)
# and sum_B sqrt(M_i) <= 5 sum_B sqrt(w_i), as each maximum is in B.
# Thus the total saving on B exceeds 14*|B|.
P = 10**4
S = P*P
NEG = -10**15
smallmax = 7
bands = [(i,i) for i in range(2,11)]
bands += [(11,16)]+[(j+1,2*j) for j in (16,32,64,128,256,512,1024,2048)]
bands += [(4097,4097)]  # sentinel, not a finite upper bound
alphabet = {c:bands for c in "FMPU"}
alphabet.update(T=[(1,1)]+bands, R=[(1,1)], Z=[(0,0)])
N = {t:len(v) for t,v in alphabet.items()}

def slots(t,a,b,c):
    if t=="Z":
        return 0,0,0
    return (a-((b==2)*(t in "MP")),
            (b-1)*(1-((b==2)*(t=="M"))),
            c-(t in "FM"))

@lru_cache(None)
def cost(d,H):
    if H<=d:
        return 0
    z=isqrt(S//d)
    return (z+(z*z*d!=S)-isqrt(S//H))**2

@lru_cache(None)
def exact_nonleaf(groups):
    groups=sorted(groups,reverse=True)
    lo=sum(m for H,a,m in groups)
    best=0
    for d in range(max(2,lo),1+sum(a for H,a,m in groups)):
        rem=d-lo
        val=0
        for H,a,m in groups:
            assert a>=m
            x=min(rem,a-m)
            val+=(m+x)*cost(d,H)
            rem-=x
        best=max(best,val)
    return min(best,S)

def exact(ts,ws):
    a,b,c,d,e=ws
    t=ts[2]
    if t=="Z":
        return 0
    H=sum(slots(ts[1],a,b,c))
    I=sum(slots(t,b,c,d))
    J=sum(slots(ts[3],c,d,e))
    if t=="R":
        return d*cost(d,J)
    A,B,C=slots(t,b,c,d)
    u=0 if t=="T" else 1 if ts[3]=="T" else 2
    low=max(cost(1,H),exact_nonleaf(((H,A,1),(I,B,0),(J,C,0))))
    high=exact_nonleaf(((H,A,1),(I,B,0),(J,C,1))) if u else 0
    return u*high+(c-u)*low-(c-(1 if t=="T" else 2))*S

# g[h,d] is an upper bound on a vertex's charge if its degree is
# >= d and every eligible neighbor has degree <= h.
g={d:np.array([(P-isqrt(d*S//h))**2 if h>d else 0
               for h in range(3*4097+1)],dtype=np.int64) for d in (1,2)}

@lru_cache(None)
def weights(ts):
    shape=tuple(N[t] for t in ts)
    if ts[2]=="Z":
        return np.zeros(shape,dtype=np.int64)
    def grid(i,col):
        return np.array([a[col] for a in alphabet[ts[i]]],dtype=np.int64).reshape(
            (1,)*i+(-1,)+(1,)*(4-i))
    a,b,c,d,e=[grid(i,1) for i in range(5)]
    lo=grid(2,0)
    H=sum(slots(ts[1],a,b,c))
    A,B,C=slots(ts[2],b,c,d)
    I=A+B+C
    J=sum(slots(ts[3],c,d,e))
    huge=(a==4097)|(b==4097)|(c==4097)|(d==4097)|(e==4097)
    if ts[2]=="R":
        w=np.where(d==1,g[1][J],g[2][J])
        w=np.where(huge,S,w)
    else:
        cap=np.maximum(np.maximum(np.where(A>0,H,0),np.where(B>0,I,0)),
                       np.where(C>0,J,0))
        v=g[2][cap]
        u=0 if ts[2]=="T" else 1 if ts[3]=="T" else 2
        base=1 if ts[2]=="T" else 2
        w=base*S-u*(S-v)-(lo-u)*(S-np.maximum(v,g[1][H]))
        w=np.where(c==4097,(base-14)*S,np.where(huge,base*S,w))
    w=np.broadcast_to(w,shape).copy()
    sh=tuple(sum(y<=smallmax for x,y in alphabet[t]) for t in ts)
    for idx in np.ndindex(sh):
        ws=tuple(alphabet[t][j][0] for t,j in zip(ts,idx))
        w[idx]=exact(ts,ws)
    return w

start=("ZZZR",np.zeros((1,1,1,1),dtype=np.int64),
       np.full((1,1,1,1),NEG,dtype=np.int64))
def step(state,v):
    hist,allv,seen=state
    w=weights(hist+v)
    a=np.max(allv[...,None]+w,axis=0)
    b=np.max(seen[...,None]+w,axis=0)
    large=np.array([x>=11 for x,y in alphabet[v]])
    b=np.where(large,a,b)
    return hist[1:]+v,a,b

def walk(st,tail):
    for v in tail:
        st=step(st,v)
    return st

def result(st):
    return int(st[1].max()),int(st[2].max())

best=list(result(walk(start,"TZZ")))
def collect(st):
    x,y=result(st)
    best[0]=max(best[0],x)
    best[1]=max(best[1],y)
collect(walk(start,"UTZZ"))
st=step(start,"F")
for m in range(31):
    done=walk(st,"PTZZ")
    collect(done)
    nxt=step(st,"M")
    if m in (0,3,6,10,20,30):
        idx=np.unravel_index(nxt[2].argmax(),nxt[2].shape)
        print("middle layers",m,"endpoint maxima",result(done),
              "best wide-prefix ending bands",
              [alphabet[t][j] for t,j in zip(nxt[0],idx)],flush=True)
    if nxt[0]==st[0] and all(np.all(x<=y) for x,y in zip(nxt[1:],st[1:])):
        print("closure certified after",m,"middle layers",flush=True)
        break
    st=nxt
else:
    print("no closure certified within iteration limit")
print("scaled maxima (unrestricted, at least one width >=11)",best,"denominator",S)
```
