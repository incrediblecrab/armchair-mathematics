```python
from math import prod
from time import monotonic
from sympy import primerange
import numpy as np

n, m = 8280, 8277
start = monotonic()

def interval(a, b):
    return ((1 << (b-a+1))-1) << a

def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def runs(ks):
    out = []
    for k in ks:
        if out and k == out[-1][1]+1:
            out[-1][1] = k
        else:
            out.append([k,k])
    return out

# Turn 3 left these labeled bands. Dropping the old 2069 constraint
# here is safe; it can be recovered as an ordinary join.
live = interval(318,3988) | interval(n-3988,n-318)
C = [1]
for k in range(m):
    C.append(C[-1]*(m-k)//(k+1))
primes = list(reversed(list(primerange(97,m+1))))
supports = {}
for p in primes:
    a,r = divmod(m,p)
    S = 0
    for i in range(a+1):
        S |= interval(i*p,i*p+r+3)
    supports[p] = S

groups, history, skipped, used = [], [], {}, set()
cap, match_cap = 1 << 28, 4096
rep = 0x0001000100010001
high = np.uint64(rep << 15)

def plan(p):
    S = live & supports[p]
    if not S:
        return
    touched = [(g,o) for g,o in groups if g & S]
    free = S
    for g,_ in touched:
        free &= ~g
    if free.bit_count() > 56:
        return
    stamp = (S,tuple((g,len(o)) for g,o in touched))
    if skipped.get(p) == stamp:
        return
    sides, sizes = [[],[]], [1,1]
    items = sorted((o for _,o in touched),key=len,reverse=True)
    items += [(0,1<<k) for k in indices(free)]
    for o in items:
        u = int(sizes[1] < sizes[0])
        sizes[u] *= len(o)
        if sizes[u] > cap:
            return
        sides[u].append(o)
    return (max(sizes),sum(sizes),-p),(S,touched,sides,sizes,stamp)

def join(p,pl):
    global live, groups
    S,touched,sides,sizes,stamp = pl
    col = {k:tuple(((-1 if (k-t)&1 else 1)*C[k-t]) % p
                   if 0 <= k-t <= m else 0 for t in range(4)) for k in indices(S)}
    bias,pp = np.uint64((32768-p)*rep),np.uint64(p)
    def add(x,y):
        z = x+y
        return z - (((z+bias)&high) >> np.uint64(15))*pp
    def pack(o,sign):
        w = [0]*4
        for k in indices(o & S):
            for t,x in enumerate(col[k]):
                w[t] += x
        return sum(((x*sign)%p) << (16*t) for t,x in enumerate(w))
    def table(arr):
        v = np.zeros(1,dtype=np.uint64)
        for x in arr:
            v = add(x[:,None],v[None,:]).ravel()
        return v
    def decode(side,i):
        o = 0
        for opts in side:
            i,j = divmod(i,len(opts))
            o |= opts[j]
        assert i == 0
        return o

    arrays = [[np.array([pack(o,sign) for o in opts],dtype=np.uint64)
               for opts in side] for side,sign in zip(sides,(1,-1))]
    options, union = [], 0
    def match(A,ai,B,bi):
        nonlocal union
        if not len(A) or not len(B):
            return True
        ia,ib = np.argsort(A),np.argsort(B)
        X,Y = A[ia],B[ib]
        lo = np.searchsorted(X,Y)
        js = np.flatnonzero(X[np.minimum(lo,len(X)-1)] == Y)
        hi = np.searchsorted(X,Y[js],side='right')
        if len(options)+int((hi-lo[js]).sum(dtype=np.int64)) > match_cap:
            return False
        for j,h in zip(js,hi):
            b = int(ib[j]) if bi is None else int(bi[ib[j]])
            y = decode(sides[1],b)
            for i in ia[lo[j]:h]:
                a = int(i) if ai is None else int(ai[i])
                o = y | decode(sides[0],a)
                options.append(o)
                union |= o
        return True

    if max(sizes) <= 1<<19:
        ok = match(table(arrays[0]),None,table(arrays[1]),None)
    else:
        def buckets(arr,N):
            h = min(range(len(arr)+1),
                    key=lambda j:max(prod(map(len,arr[:j])),prod(map(len,arr[j:]))))
            low,up = table(arr[:h]),table(arr[h:])
            stride = len(low)
            top = (low >> np.uint64(48)).astype(np.int32)
            ix = np.argsort(top)
            top = top[ix]
            lookup = np.searchsorted(np.concatenate((top,top+p)),np.arange(2*p+1))
            ix = np.tile(ix.astype(np.uint32),2)
            low = np.tile(low[np.argsort((low >> np.uint64(48)).astype(np.int32),
                                         kind='stable')],2) if False else np.tile(low[ix[:stride]],2)
            utop = (up >> np.uint64(48)).astype(np.int32)
            def layout(b,e):
                z = (b-utop)%p
                lo = lookup[z]
                cnt = lookup[z+e-b]-lo
                return lo,cnt
            def size(b,e):
                return int(layout(b,e)[1].sum())
            def emit(b,e):
                lo,cnt = layout(b,e)
                ends = np.cumsum(cnt)
                u = np.repeat(np.arange(len(up),dtype=np.int32),cnt)
                v = (lo-ends+cnt)[u] + np.arange(int(ends[-1]),dtype=np.int32)
                return add(low[v],up[u]), ix[v]+u.astype(np.uint32)*np.uint32(stride)
            return size,emit
        F,G = [buckets(arr,N) for arr,N in zip(arrays,sizes)]
        width = max(1,min(p,(p*(1<<19))//max(sizes)))
        todo = [(b,min(b+width,p)) for b in range(0,p,width)][::-1]
        ok = True
        scanned = [0,0]
        while todo:
            b,e = todo.pop()
            sa,sb = F[0](b,e),G[0](b,e)
            if max(sa,sb)>1<<21:
                if e-b==1:
                    ok = False
                    break
                mid = (b+e)//2
                todo.extend([(mid,e),(b,mid)])
                continue
            scanned[0] += sa
            scanned[1] += sb
            if sa and sb and not match(*F[1](b,e),*G[1](b,e)):
                ok = False
                break
        if ok:
            assert scanned == sizes
    if not ok:
        skipped[p] = stamp
        print("deferred",p,"columns",S.bit_count(),flush=True)
        return
    assert len(set(options)) == len(options) and 0 in options
    assert all(all(sum(col[k][t] for k in indices(o & S))%p == 0
                   for t in range(4)) for o in options)
    domain = S
    for g,_ in touched:
        domain |= g
    old = live.bit_count()
    live = (live & ~domain) | union
    groups = [(g,o) for g,o in groups if not (g & S)]
    if len(options) != 1 << union.bit_count():
        groups.append((union,tuple(options)))
    rec = (p,S.bit_count(),*sizes,len(options),old-live.bit_count())
    history.append(rec)
    used.add(p)
    if max(sizes)>=1<<22 or len(options)>1 or len(history)%30==0:
        print("join (prime,columns,half sizes,matches,new zeros)",rec,flush=True)

while monotonic()-start < 210:
    if (live & interval(2989,n-2989)) == 0:
        break
    best = None
    for p in primes:
        if p in used:
            continue
        z = plan(p)
        if z is not None and (best is None or z[0] < best[0]):
            best = (z[0],p,z[1])
    if best is None:
        break
    join(best[1],best[2])

fold = sorted({min(k,n-k) for k in indices(live)})
print("used prime sequence",[r[0] for r in history])
print("labeled support",runs(indices(live)),"folded size",len(fold))
print("group domains and counts",[(runs(indices(g)),len(o)) for g,o in groups])
nexts = sorted(((live&supports[p]).bit_count(),p) for p in primes
               if p not in used and live&supports[p])
print("smallest outstanding joins",nexts[:18])

B = [1]
for k in range(n//2):
    B.append(B[-1]*(n-k)//(k+1))
mult = {k:((live>>k)&1) + (0 if k==n-k else (live>>(n-k))&1) for k in fold}
W,V = [0,0],[0,0]
bn,bd,bt = 0,1,None
failed = []
for t in range(n//2+1):
    k = t-2
    if k in mult:
        w = mult[k]*B[k]
        W[k&1] += w
        V[k&1] += w*(n-2*k)**2
    if t not in mult:
        continue
    a = n-2*t
    root = (a+4)**2
    opp = V[t&1]-root*W[t&1]
    if t-1 in mult:
        opp += mult[t-1]*B[t-1]*(root-(a+2)**2)
    lead = B[t]*(root-a*a)
    assert opp >= 0
    if opp*bd > bn*lead:
        bn,bd,bt = opp,lead,t
    if opp >= lead:
        failed.append(t)
print("quadratic leading tests",len(fold),"inconclusive",runs(failed),
      "max floor(1e9 R)",10**9*bn//bd,"at",bt,
      "seconds",round(monotonic()-start,2))
```
