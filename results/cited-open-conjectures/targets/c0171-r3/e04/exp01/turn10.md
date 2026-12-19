```python
from functools import lru_cache
from itertools import product
from math import isqrt
import numpy as np

# Try to shrink the all-width certificate so the recurrence can be
# reproduced with scalar integer weights and a short list of intervals.
S = 10**6
BIG = 65537
INF = 3*BIG+1
BAD = -10**13
assert (199*16*256)**2 > 3*(100*25*188)**2

@lru_cache(None)
def g(d,h):
    if h == INF:
        return S
    if h <= d:
        return 0
    return S+(S*d-isqrt(4*S*S*d*h)+h-1)//h

@lru_cache(None)
def opts(A,B,C,H,I,J,send):
    groups=sorted(((H,A-1),(I,B),(J,C-send)),reverse=True)
    top=max(h for h,n in ((H,A),(I,B),(J,C)) if n)
    ans=g(9,top) if I>=9 else 0
    for d in range(2,min(8,I)+1):
        m=d-1-send
        s=g(d,H)+send*g(d,J)
        for h,n in groups:
            take=min(m,n)
            m-=take
            s+=take*g(d,h)
        if not m:
            ans=max(ans,(s+d-1)//d)
    return ans

def check(bands,K,exact):
    Dmax=K+2 if exact else INF
    types={t:tuple((t,l,h) for l,h in bands) for t in 'FMPU'}
    types.update(T=(('T',1,1),)+tuple(('T',l,h) for l,h in bands),
                 R=(('R',1,1),),Z=(('Z',0,0),))
    def shape(h):
        return tuple(len(types[t]) for t in h)
    @lru_cache(None)
    def slots(a,b,c):
        t,_,w=b
        return (a[2]-int(w==2 and t in 'MP'),
                0 if w==2 and t=='M' else w-1,
                c[2]-int(t in 'FM'))
    @lru_cache(None)
    def cap(a,b,c):
        if b[0]=='Z': return 0
        if BIG in (a[2],b[2],c[2]): return INF
        return min(Dmax,sum(slots(a,b,c)))
    def score(a,b,c,d,e):
        t,l,h=c
        if t=='Z': return 0
        base=1 if t=='T' else 2
        if h==BIG: return (base-188)*S
        H,I,J=cap(a,b,c),cap(b,c,d),cap(c,d,e)
        if t=='R': return g(d[1],J)
        A,B,C=slots(b,c,d)
        send=0 if t=='T' else 1 if d[0]=='T' else 2
        q=max(g(1,H),opts(A,B,C,H,I,J,0))
        v=opts(A,B,C,H,I,J,1) if send else 0
        return base*S-send*(S-v)-(l-send)*(S-q)
    @lru_cache(None)
    def W(ts):
        return np.fromiter((score(*s) for s in product(*(types[t] for t in ts))),
                           dtype=np.int64).reshape(shape(ts))
    def append(h,t,V):
        ws=W(h+t)
        out=[]
        for j in range(K+1):
            Y=np.full(shape(h[1:]+t),BAD,dtype=np.int64)
            for i,(_,l,_) in enumerate(types[t]):
                ex=0 if t=='Z' else l-(1 if t=='T' else 2)
                if not exact or ex<=j:
                    Y[...,i]=V[max(0,j-ex)][...,i]
            out.append(np.where(Y==BAD,BAD,Y+ws).max(axis=-1))
        return out
    @lru_cache(None)
    def finish(h,s):
        if not s:
            return [np.full(shape(h),0 if j==0 else BAD,dtype=np.int64)
                    for j in range(K+1)]
        return append(h,s[0],finish(h[1:]+s[0],s[1:]))
    def join(X,Y): return [np.maximum(x,y) for x,y in zip(X,Y)]
    E=finish('MMMM','PTZZ')
    V=E
    for it in range(1,31):
        T=join(E,append('MMMM','M',V))
        if all(np.array_equal(x,y) for x,y in zip(T,V)): break
        V=T
    else:
        print("no closure for",bands,flush=True)
        return
    def pref(h):
        if h=='MMMM': return V
        return join(finish(h,'PTZZ'),append(h,'M',pref(h[1:]+'M')))
    h='ZZZR'
    sol=join(join(finish(h,'TZZ'),finish(h,'UTZZ')),append(h,'F',pref('ZZRF')))
    print("bands",bands,"exact" if exact else "threshold","K",K,"iterations",it,
          "Q-k upper numerator",int(sol[K].item()),"denominator",S,flush=True)
    W.cache_clear()
    finish.cache_clear()
    opts.cache_clear()

for k in (1,2):
    check([(i,i) for i in range(2,k+3)],k,True)
for small in (5,8,10):
    bands=[(i,i) for i in range(2,small+1)]
    if small<8: bands.append((small+1,8))
    if small<10: bands.append((9,10))
    bands.extend([(11,16),(17,32),(33,128),(129,1024),(1025,65536),(BIG,BIG)])
    check(bands,3,False)
```
