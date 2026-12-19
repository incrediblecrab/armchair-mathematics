```python
from math import comb, prod
from time import monotonic
from sympy import primerange
import numpy as np

n, m = 8280, 8277
start = monotonic()

def interval(a, b):
    return ((1 << (b-a+1))-1) << a

def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def runs(ks):
    out = []
    for k in ks:
        if out and k == out[-1][1]+1:
            out[-1][1] = k
        else:
            out.append([k,k])
    return out

# Turn 1 certified exactly these remaining labeled positions. Releasing
# its 34-way constraint initially only enlarges the search space.
seed = list(range(135,4073)) + list(range(4208,8146))
live = sum(1 << k for k in seed)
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

groups = []
used = set()
skipped = {}
history = []
cap = 1 << 24
rep = 0x0001000100010001
high = np.uint64(rep << 15)

def plan(p):
    S = live & supports[p]
    if not S:
        return None
    touched = [(g,o) for g,o in groups if g & S]
    free = S
    for g,o in touched:
        free &= ~g
    nf = free.bit_count()
    if nf > 48:
        return None
    sizes = [1,1]
    sides = [[],[]]
    for o in sorted([o for _,o in touched],key=len,reverse=True):
        u = int(sizes[1] < sizes[0])
        sizes[u] *= len(o)
        sides[u].append(o)
    for k in indices(free):
        u = int(sizes[1] < sizes[0])
        sizes[u] *= 2
        sides[u].append((0,1 << k))
    if max(sizes)>cap:
        return None
    stamp = (S,tuple(g for g,o in touched),tuple(len(o) for g,o in touched))
    if skipped.get(p) == stamp:
        return None
    return (max(sizes),sum(sizes),-p), (S,touched,sides,sizes,stamp)

def join(p,pl):
    global groups,live
    S,touched,sides,sizes,stamp = pl
    col = {}
    for k in indices(S):
        col[k] = tuple(((-1 if (k-t)&1 else 1)*C[k-t])%p
                       if 0 <= k-t <= m else 0 for t in range(4))
    bias = np.uint64((32768-p)*rep)
    pp = np.uint64(p)
    def add(x,y):
        z = x+y
        return z - (((z+bias)&high) >> np.uint64(15))*pp
    def pack(o,sign):
        w = [0]*4
        for k in indices(o & S):
            for t,c in enumerate(col[k]):
                w[t] += c
        return sum(((x*sign)%p) << (16*t) for t,x in enumerate(w))
    def stream(side,sign):
        arr = [np.array([pack(o,sign) for o in opts],dtype=np.uint64) for opts in side]
        def table(aa):
            v = np.zeros(1,dtype=np.uint64)
            for x in aa:
                v = add(x[:,None],v[None,:]).ravel()
            return v
        h,b = 0,1
        while h<len(arr) and b*len(arr[h])<=65536:
            b *= len(arr[h])
            h += 1
        low,upper = table(arr[:h]),table(arr[h:])
        def gen():
            for i,z in enumerate(upper):
                yield i*b,add(low,z)
        return gen
    def decode(side,i):
        x = 0
        for opts in side:
            i,j = divmod(i,len(opts))
            x |= opts[j]
        assert not i
        return x
    # Sorting just the keys keeps a 2^24-entry half-table at 128 MiB.
    L,R = sides
    if sizes[0]>sizes[1]:
        L,R = R,L
    A,B = stream(L,1),stream(R,-1)
    K = np.empty(prod(map(len,L)),dtype=np.uint64)
    for i,x in A():
        K[i:i+len(x)] = x
    K.sort()
    right = {}
    count = 0
    for off,x in B():
        order = np.argsort(x)
        y = x[order]
        pos = np.searchsorted(K,y)
        ok = np.flatnonzero(K[np.minimum(pos,len(K)-1)] == y)
        if len(ok):
            hi = np.searchsorted(K,y[ok],side='right')
            count += int(np.sum(hi-pos[ok],dtype=np.int64))
            if count > 8192:
                skipped[p] = stamp
                print("deferred",p,"at least",count,"matches",flush=True)
                return
            for j in ok:
                right.setdefault(int(y[j]),[]).append(off+int(order[j]))
    del K
    assert count>0
    targets = np.array(sorted(right),dtype=np.uint64)
    options = []
    union = 0
    for off,x in A():
        if len(targets)==1:
            ok = np.flatnonzero(x==targets[0])
        else:
            j = np.searchsorted(targets,x)
            ok = np.flatnonzero(targets[np.minimum(j,len(targets)-1)] == x)
        for i in ok:
            a = decode(L,off+int(i))
            for j in right[int(x[i])]:
                o = a | decode(R,j)
                options.append(o)
                union |= o
    assert len(set(options))==len(options)==count and 0 in options
    domain = S
    for g,_ in touched:
        domain |= g
    old = live.bit_count()
    live = (live & ~domain) | union
    groups = [(g,o) for g,o in groups if not (g & S)]
    if count != 1 << union.bit_count():
        groups.append((union,tuple(options)))
    used.add(p)
    rec = (p,S.bit_count(),*sizes,count,old-live.bit_count())
    history.append(rec)
    if max(sizes)>=1<<18 or count>1 or len(history)<=4:
        print("join (p,cols,half sizes,matches,new zeros)",rec,flush=True)

while monotonic()-start < 215:
    plans = []
    for p in primes:
        if p not in used:
            z = plan(p)
            if z is not None:
                plans.append((z[0],p,z[1]))
    if not plans:
        break
    _,p,pl = min(plans,key=lambda z:z[0])
    join(p,pl)

fold = sorted({min(k,n-k) for k in indices(live)})
print("joins",len(history),"max half",max((max(r[2:4]) for r in history),default=0),
      "live",live.bit_count(),"folded runs",runs(fold),
      "groups",[(runs(indices(g)),len(o)) for g,o in groups],flush=True)
nexts = sorted(((live&supports[p]).bit_count(),p) for p in primes
               if p not in used and live&supports[p])
print("smallest remaining raw joins",nexts[:18],flush=True)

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
    assert opp>=0
    if opp*bd > bn*lead:
        bn,bd,bt = opp,lead,t
    if opp>=lead:
        failed.append(t)
print("leading tests",len(fold),"inconclusive",runs(failed),
      "max floor(1e9 R)",10**9*bn//bd,"at",bt,
      "seconds",round(monotonic()-start,2),flush=True)
```
