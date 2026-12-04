```python
from functools import lru_cache
from itertools import product
from math import isqrt
import numpy as np

# Max-plus closure: no bound on radius or number of defects.
# Seek Q <= 9k/10 + B for all templates of bounded layer width.
P = 10**6
S = P*P
Z, R = ('-',0), ('R',1)

@lru_cache(None)
def cost(d,H):
    if d >= H:
        return 0
    a = isqrt(S//d)
    return (a + (a*a*d != S) - isqrt(S//H))**2

@lru_cache(None)
def slots(a,b,c):
    t,w = b
    if b == Z:
        return 0,0,0
    return (a[1] - (w==2 and t in ('M','P')),
            0 if t=='M' and w==2 else w-1,
            c[1] - (t in ('F','M')))

@lru_cache(None)
def D(a,b,c):
    return sum(slots(a,b,c))

@lru_cache(None)
def nonleaf(groups):
    groups = sorted(groups,reverse=True)
    low = sum(m for H,a,m in groups)
    best = -S
    for d in range(max(2,low),1+sum(a for H,a,m in groups)):
        left = d-low
        val = 0
        for H,a,m in groups:
            assert a >= m
            x = min(left,a-m)
            left -= x
            val += (x+m)*cost(d,H)
        best = max(best,val)
    return best

@lru_cache(None)
def weight(a,b,c,d,e):
    if c == Z:
        return 0
    t,w = c
    H,I,J = D(a,b,c),D(b,c,d),D(c,d,e)
    if t=='R':
        return d[1]*cost(d[1],J)
    A,B,C = slots(b,c,d)
    u = 0 if t=='T' else 1 if d[0]=='T' else 2
    low = max(cost(1,H),nonleaf(((H,A,1),(I,B,0),(J,C,0))))
    high = nonleaf(((H,A,1),(I,B,0),(J,C,1))) if u else 0
    return u*high + (w-u)*low - 9*(S//10)*(w-(1 if t=='T' else 2))

def endpoint(hist,tail):
    val = 0
    for v in tail+(Z,Z):
        val += weight(*hist,v)
        hist = hist[1:]+(v,)
    return val

def run(W):
    widths = range(2,W+1)
    F,M,E = [tuple((t,w) for w in widths) for t in ('F','M','P')]
    T = tuple(('T',w) for w in range(1,W+1))
    tails = list(product(E,T))
    A = len(M)
    shape = (A,)*4
    # Value of ending immediately, after four ordinary middle layers.
    end = np.empty(shape,dtype=np.int64)
    edge = np.empty(shape+(A,),dtype=np.int64)
    for idx in np.ndindex(shape):
        hist = tuple(M[i] for i in idx)
        end[idx] = max(endpoint(hist,s) for s in tails)
        edge[idx] = [weight(*hist,v) for v in M]
    val = end.copy()
    for it in range(1,100):
        new = np.maximum(end, (edge+val[None,...]).max(axis=-1))
        if np.array_equal(new,val):
            break
        val = new
    else:
        print("W",W,"no fixed point after",it,"iterations",flush=True)
        return
    @lru_cache(None)
    def prefix(hist):
        if all(v[0]=='M' for v in hist):
            return int(val[tuple(v[1]-2 for v in hist)])
        return max(max(endpoint(hist,s) for s in tails),
                   max(weight(*hist,v)+prefix(hist[1:]+(v,)) for v in M))
    start=(Z,Z,Z,R)
    small=max(max(endpoint(start,(t,)) for t in T),
              max(endpoint(start,(('U',w),t)) for w in widths for t in T))
    B=max(small,max(prefix(start[1:]+(f,)) for f in F))
    print("W",W,"fixed point iterations",it,"B numerator",B,
          "denominator",S,"strictly eliminates every k >=",10*B//S+1,
          "max tail bound for four middle layers",int(val.max()),flush=True)
    prefix.cache_clear()
    weight.cache_clear()

for W in (4,6,8,10):
    run(W)
```
