```python
from functools import lru_cache
from math import isqrt
import numpy as np

# Independent layer-envelope calculation. Track k >= j for j=0,...,5,
# so a positive value at k=0 cannot mask the result for nonzero excess.
P = 1000
S = P * P
BIG = 4097
INF = 3 * BIG + 1
NEG = -10**15
bands = [(i,i) for i in range(2,11)] + [(11,16)]
bands += [(i+1,2*i) for i in (16,32,64,128,256,512,1024,2048)]
bands += [(BIG,BIG)]
alph = {t:bands for t in "FMPU"}
alph.update(Z=[(0,0)], R=[(1,1)], T=[(1,1)]+bands)

# Savings averaged over the unbounded-band layers exceed 47 each.
assert 3*64**2 >= 100**2
assert (199*16*64)**2 > 3*(100*25*47)**2

@lru_cache(None)
def g(d):
    return np.array([0 if h <= d else (P-isqrt(d*S//h))**2
                     for h in range(INF)] + [S], dtype=np.int64)

def slots(t,a,b,c):
    if t == "Z":
        return (0,0,0)
    return (a-int(t in "MP")*(b==2),
            (b-1)*(1-int(t=="M")*(b==2)),
            c-int(t in "FM"))

def cap(t,a,b,c):
    if t == "Z":
        return 0
    return np.where((a==BIG)|(b==BIG)|(c==BIG), INF, sum(slots(t,a,b,c)))

@lru_cache(None)
def weights(ts):
    shape = tuple(len(alph[t]) for t in ts)
    out = np.zeros(shape,dtype=np.int64)
    t = ts[2]
    if t=="Z":
        return out
    def grid(i,col):
        return np.array([x[col] for x in alph[ts[i]]],dtype=np.int32).reshape(
            (1,)*(i-1)+(-1,)+(1,)*(4-i))
    b,c,d,e = [grid(i,1) for i in range(1,5)]
    lo = grid(2,0)
    I,J = cap(t,b,c,d),cap(ts[3],c,d,e)
    if t=="R":
        for j,(lower,_) in enumerate(alph[ts[3]]):
            out[:,:,:,j:j+1,:] = g(lower)[J[:,:,j:j+1,:]]
        return out

    A,B,C = slots(t,b,c,d)
    u = 0 if t=="T" else 1 if ts[3]=="T" else 2
    base = 1 if t=="T" else 2
    for ai,(_,a) in enumerate(alph[ts[0]]):
        H = cap(ts[1],a,b,c)
        maxh = np.maximum(H,np.maximum(np.where(B>0,I,0),np.where(C>0,J,0)))
        def best(send):
            # Sort the three optional-neighbor groups by degree cap.
            # Truncation to eight slots also works for an unbounded band.
            hs = [H,I,J]
            ns = [np.minimum(8,x) for x in (A-1,B,C-send)]
            assert all(np.all(x>=0) for x in ns)
            for i,j in ((0,1),(1,2),(0,1)):
                swap = hs[i]<hs[j]
                hs[i],hs[j] = np.maximum(hs[i],hs[j]),np.minimum(hs[i],hs[j])
                ns[i],ns[j] = np.where(swap,ns[j],ns[i]),np.where(swap,ns[i],ns[j])
            ans = np.where(I>=9,g(9)[maxh],0)
            for dv in range(2,9):
                rem = dv-1-send
                num = g(dv)[H]+send*g(dv)[J]
                for h,numslots in zip(hs,ns):
                    take = np.minimum(numslots,rem)
                    num = num+take*g(dv)[h]
                    rem = rem-take
                ans = np.maximum(ans,np.where(rem==0,(num+dv-1)//dv,0))
            return ans
        low = np.maximum(g(1)[H],best(0))
        high = best(1) if u else 0
        out[ai] = np.where(c==BIG,(base-47)*S,
                           base*S-u*(S-high)-(lo-u)*(S-low))
    return out

start = ("ZZZR",[np.full((1,1,1,1),0 if j==0 else NEG,dtype=np.int64)
                 for j in range(6)])
def step(st,t):
    hist,vs = st
    w = weights(hist+t)
    plain = [(v[...,None]+w).max(axis=0) for v in vs]
    # At thresholds <=5 the excess of each band is either exact or >=5.
    extra = np.array([max(0,lo-(1 if t=="T" else 2)) for lo,hi in alph[t]])
    vals = []
    for j in range(6):
        x = plain[j].copy()
        for q in range(j):
            mask = np.maximum(0,j-extra)==q
            x[...,mask] = plain[q][...,mask]
        vals.append(x)
    return hist[1:]+t,vals
def walk(st,word):
    for t in word:
        st=step(st,t)
    return st
def maxima(st):
    return np.array([int(v.max()) for v in st[1]])

best=np.maximum(maxima(walk(start,"TZZ")),maxima(walk(start,"UTZZ")))
st=step(start,"F")
for m in range(41):
    out=maxima(walk(st,"PTZZ"))
    best=np.maximum(best,out)
    if m in (0,3,6,12,20,40):
        print("middle layers",m,"endpoint maxima",out.tolist(),flush=True)
    nxt=step(st,"M")
    if nxt[0]==st[0] and all(np.all(x<=y) for x,y in zip(nxt[1],st[1])):
        print("entrywise closure at",m,"middle layers;",st[1][0].size,
              "width histories per threshold",flush=True)
        break
    st=nxt
else:
    print("NO CLOSURE")
print("global upper bounds on Q-k for k>=0,1,...,5:",
      best.tolist(),"divided by",S)
```
