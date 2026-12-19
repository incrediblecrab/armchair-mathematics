```python
from functools import lru_cache
from math import isqrt

P = 10**8
S = P*P
Z, R, M2 = ('-',0), ('R',1), ('M',2)

@lru_cache(None)
def cost(d,H):
    if d >= H:
        return 0
    a = isqrt(S//d)
    return (a + (a*a*d != S) - isqrt(S//H))**2

@lru_cache(None)
def slots(left,here,right):
    t,w = here
    if t == '-':
        return (0,0,0)
    A = left[1] - (w==2 and t in ('M','P'))
    B = 0 if t=='M' and w==2 else w-1
    C = right[1] - (t in ('F','M'))
    return (A,B,C)

@lru_cache(None)
def nonleaf(D, groups):
    # For fixed degree use required slots, then fill remaining slots
    # in decreasing order of neighbor degree cap; this maximizes the bound.
    groups = sorted(groups, reverse=True)
    low = sum(m for H,a,m in groups)
    best = -1
    for d in range(max(2,low),D+1):
        left = d-low
        val = 0
        for H,a,m in groups:
            if a<m:
                break
            extra = min(left,a-m)
            left -= extra
            val += (m+extra)*cost(d,H)
        else:
            if left==0:
                best=max(best,val)
    return best

def run(k):
    def D(a,b,c):
        return min(k+2,sum(slots(a,b,c)))

    @lru_cache(None)
    def score(a,b,c,d,e):
        t,w = c
        H,I,J = D(a,b,c), D(b,c,d), D(c,d,e)
        if t=='R':
            return w*d[1]*cost(d[1],J)
        A,B,C = slots(b,c,d)
        def bound(send):
            return nonleaf(I,((H,A,1),(I,B,0),(J,C,send)))
        # At least two distinct vertices must send to an interior next
        # layer, or one to the terminal layer. Each also needs a parent.
        senders = 0 if t=='T' else 1 if d[0]=='T' else 2
        return (senders*bound(1) if senders else 0) + (
            w-senders)*max(cost(1,H),bound(0))

    def append(hist,v):
        return hist[1:]+(v,), score(*hist,v)

    def finish(hist,tail):
        val=0
        for v in tail+(Z,Z):
            hist,inc=append(hist,v)
            val+=inc
        return val

    @lru_cache(None)
    def dp(hist,left):
        # Either finish with the explicit penultimate and terminal,
        # or append another middle layer. Extra width is the budget.
        best=(-1,())
        for p in range(left+1):
            tail=(('P',2+p),('T',1+left-p))
            best=max(best,(finish(hist,tail),tail))
        for x in range(left+1):
            if x==0 and hist[-3:]==(M2,)*3:
                continue
            v=('M',2+x)
            h,inc=append(hist,v)
            val,tail=dp(h,left-x)
            best=max(best,(val+inc,(v,)+tail))
        return best

    start=(Z,Z,Z,R)
    # At radius 1 or 2, layer U is both first and penultimate.
    high=(finish(start,(('T',1+k),)),(1,1+k))
    for f in range(k+1):
        tail=(('U',2+f),('T',1+k-f))
        high=max(high,(finish(start,tail),tuple(x[1] for x in (R,)+tail)))
        v=('F',2+f)
        # No vertex charge before root; h contains two padding symbols.
        h=start[1:]+(v,)
        val,rest=dp(h,k-f)
        high=max(high,(val,tuple(x[1] for x in (R,v)+rest)))
    print("k",k,"largest upper bound",f"{high[0]}/{S}",
          "all rejected",high[0]<=k*S,"at",high[1],
          "DP states",dp.cache_info().currsize,flush=True)
    dp.cache_clear()
    score.cache_clear()

# The first append to start in finish() finalizes a padding symbol.
# It has zero score, not a vertex.
_orig_slots=slots
for k in range(1,13):
    # For padding score, w=0 and no valid parent; use a zero-cost
    # guard rather than applying the leaf/sender bounds to padding.
    # Implement the guard at the cache decorator for score only.
    old_cache=lru_cache
    def lru_cache(maxsize):
        def wrap(fn):
            if fn.__name__=='score':
                return old_cache(maxsize)(
                    lambda a,b,c,d,e: 0 if c==Z else fn(a,b,c,d,e))
            return old_cache(maxsize)(fn)
        return wrap
    try:
        run(k)
    finally:
        lru_cache=old_cache
```
