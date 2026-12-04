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
    result = []
    for k in ks:
        if result and result[-1][1] == k-1:
            result[-1][1] = k
        else:
            result.append([k,k])
    return result

live = interval(492,3906) | interval(4374,7788)
# Releasing the old 2069 constraint is conservative. Neither of the
# next two primes sees its ten positions.
groups = []
C = [1]
for k in range(m):
    C.append(C[-1]*(m-k)//(k+1))
primes = list(reversed(list(primerange(97,m+1))))
supports = {}
for p in primes:
    a,r = divmod(m,p)
    v = 0
    for i in range(a+1):
        v |= interval(i*p,i*p+r+3)
    supports[p] = v

rep = 0x0001000100010001
high = np.uint64(rep << 15)
used, skipped, history = set(), {}, []

def plan(p, cap):
    S = live & supports[p]
    if not S:
        return
    touched = [(g,o) for g,o in groups if g & S]
    free = S
    for g,_ in touched:
        free &= ~g
    if (1 << free.bit_count()) > cap*cap:
        return
    stamp = (S,tuple((g,len(o)) for g,o in touched))
    if skipped.get(p) == stamp:
        return
    items = sorted((o for _,o in touched),key=len,reverse=True)
    items += [(0,1 << k) for k in indices(free)]
    sizes, sides = [1,1], [[],[]]
    if not touched:
        h = len(items)//2
        sides = [items[:h],items[h:]]
        sizes = [1 << len(side) for side in sides]
    else:
        for o in items:
            u = int(sizes[1] < sizes[0])
            sizes[u] *= len(o)
            sides[u].append(o)
    if max(sizes) <= cap:
        return S,touched,sides,sizes,stamp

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
        if len(options)+int((hi-lo[js]).sum(dtype=np.int64)) > 8192:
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
        def buckets(arr):
            h = min(range(len(arr)+1),
                    key=lambda j:max(prod(map(len,arr[:j])),prod(map(len,arr[j:]))))
            low,up = table(arr[:h]),table(arr[h:])
            stride = len(low)
            top = (low >> np.uint64(48)).astype(np.int32)
            ix = np.argsort(top)
            top = top[ix]
            lookup = np.searchsorted(np.concatenate((top,top+p)),np.arange(2*p+1))
            low = np.tile(low[ix],2)
            ix = np.tile(ix.astype(np.uint32),2)
            utop = (up >> np.uint64(48)).astype(np.int32)
            def layout(b,e):
                z = (b-utop)%p
                lo = lookup[z]
                return lo,lookup[z+e-b]-lo
            def emit(lo,cnt):
                ends = np.cumsum(cnt)
                u = np.repeat(np.arange(len(up),dtype=np.int32),cnt)
                v = (lo-ends+cnt)[u] + np.arange(int(ends[-1]),dtype=np.int32)
                return add(low[v],up[u]), ix[v]+u.astype(np.uint32)*np.uint32(stride)
            return layout,emit
        F,G = map(buckets,arrays)
        width = max(1,min(p,(p*(1<<19))//max(sizes)))
        todo = [(b,min(b+width,p)) for b in range(0,p,width)][::-1]
        scanned = [0,0]
        ok = True
        while todo:
            b,e = todo.pop()
            la,lb = F[0](b,e),G[0](b,e)
            sa,sb = int(la[1].sum()),int(lb[1].sum())
            if max(sa,sb)>1<<21:
                if e-b==1:
                    ok = False
                    break
                mid = (b+e)//2
                todo.extend([(mid,e),(b,mid)])
                continue
            scanned[0] += sa
            scanned[1] += sb
            if sa and sb and not match(*F[1](*la),*G[1](*lb)):
                ok = False
                break
        if ok:
            assert scanned == sizes
    if not ok:
        skipped[p] = stamp
        print("deferred",p,"columns",S.bit_count(),flush=True)
        return False

    assert len(set(options)) == len(options) and 0 in options
    assert all(all(sum(col[k][t] for k in indices(o & S))%p == 0
                   for t in range(4)) for o in options)
    for g,oldopts in touched:
        allowed = set(oldopts)
        assert all((o & g) in allowed for o in options)
        if p == 7759:
            from collections import Counter
            extensions = Counter(o & g for o in options)
            print("7759 extension multiplicities",
                  sorted(Counter(extensions[o] for o in oldopts).items()),flush=True)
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
    if p in (3889,7759) or max(sizes)>=1<<22 or len(options)>1:
        print("prime,columns,half sizes,matches,new zeros",rec,
              "seconds",round(monotonic()-start,2),flush=True)
    return True

for p in (3889,7759):
    pl = plan(p,1<<29)
    assert pl is not None
    if not join(p,pl):
        break

while monotonic()-start < 215 and live & interval(2989,n-2989):
    best = None
    for p in primes:
        if p in used or p in (2753,2063):
            continue
        pl = plan(p,1<<26)
        if pl is not None:
            cost = (max(pl[3]),sum(pl[3]),-p)
            if best is None or cost < best[0]:
                best = (cost,p,pl)
    if best is None:
        break
    join(best[1],best[2])

fold = sorted({min(k,n-k) for k in indices(live)})
print("prime sequence",[r[0] for r in history])
print("labeled support",runs(indices(live)),"folded size",len(fold))
for g,opts in groups:
    ks = list(indices(g))
    print("group",runs(ks),"count",len(opts),
          "masks in ascending domain order",
          [hex(sum(((o>>k)&1)<<i for i,k in enumerate(ks))) for o in opts]
          if len(opts)<=100 else "rebuild by prime sequence")
print("smallest outstanding joins",
      sorted(((live&supports[p]).bit_count(),p) for p in primes
             if p not in used and live&supports[p])[:20])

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
print("leading tests",len(fold),"inconclusive",runs(failed),
      "max floor(1e9 R)",10**9*bn//bd,"at",bt,
      "seconds",round(monotonic()-start,2))
```
