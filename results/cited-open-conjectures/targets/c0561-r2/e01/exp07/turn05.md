```python
from math import comb
from itertools import combinations, islice
from functools import lru_cache
from time import monotonic
import numpy as np

# Extend the two-rank experiment without allocating the 2^n ground cube.
@lru_cache(maxsize=90000)
def le(j, q):
    """Number of weight-j nonnegative masks <= q."""
    if q < 0 or j > q.bit_length(): return 0
    if j == 0: return 1
    t = q.bit_length()-1
    return comb(t,j) + le(j-1,q ^ (1<<t))

@lru_cache(maxsize=50000)
def unrank(n,j,a):
    assert 1 <= a <= comb(n,j)
    x = 0
    while j:
        n -= 1
        z = comb(n,j)
        if a > z:
            x |= 1<<n
            a -= z
            j -= 1
    return x

def shadow_end(x,h,r):
    # The r-shadow of an ordinary h-prefix is an ordinary r-prefix,
    # ending at the r highest bits of its last h-set.
    for _ in range(h-r): x &= x-1
    return x

def kth_reverse_survivor(n,r,q,b):
    """Reverse key of the b-th r-set whose ordinary key is > q."""
    p = rev = 0
    j = r
    for i in range(n):
        if not j: break
        if n-i == j:
            rev |= (1<<j)-1
            break
        # Put 0 at ordinary position i; p fixes the lower i+1 bits.
        # Count high completions z with (z<<(i+1)) + p > q.
        lim = (q>>(i+1)) - (p > (q & ((1<<(i+1))-1)))
        cnt = comb(n-i-1,j) - le(j,lim)
        if b > cnt:
            b -= cnt
            p |= 1<<i
            rev |= 1<<(n-i-1)
            j -= 1
    return rev

def reverse(n,x): return int(f"{x:0{n}b}"[::-1],2)

# Independently check every shadow boundary, and reverse order statistics,
# on a small cube before using the compressed routines.
n0 = 7
L0 = [[x for x in range(1<<n0) if x.bit_count()==j] for j in range(n0+1)]
for h in range(2,n0):
    for r in range(1,h):
        for a,x in enumerate(L0[h],1):
            assert unrank(n0,h,a)==x
            q = shadow_end(x,h,r)
            V = sorted(reverse(n0,y) for y in L0[r] if all(y&z!=y for z in L0[h][:a]))
            assert V==sorted(reverse(n0,y) for y in L0[r] if y>q)
            assert len(V)==comb(n0,r)-le(r,q)
            assert all(kth_reverse_survivor(n0,r,q,b)==v for b,v in enumerate(V,1))

class TimeCut(Exception): pass

def search(n,d,deadline):
    k, N, bound = d+1, 1<<n, comb(n,d)
    assert n < 31
    best, params = bound-d, (d+1,d,1,comb(n,d))
    pop = np.array([t.bit_count() for t in range(1<<k)],dtype=np.int16)
    def data(probes):
        ts,rt,lo,hi,rhi = [[] for _ in range(5)]
        for s in probes:
            inside = [i for i in range(n) if s>>i&1]
            outside = [i for i in range(n) if not (s>>i&1)]
            t,rt0 = [0],[0]
            for i in inside:
                t += [v|(1<<i) for v in t]
                rt0 += [v|(1<<(n-1-i)) for v in rt0]
            l,h,rh = [0],[0],[0]
            for i,j in zip(outside,outside[::-1]):
                l.append(l[-1]|1<<i)
                h.append(h[-1]|1<<j)
                rh.append(rh[-1]|1<<(n-1-j))
            ts.append(t); rt.append(rt0); lo.append(l); hi.append(h); rhi.append(rh)
        return tuple(np.array(a,dtype=np.int32) for a in (ts,rt,lo,hi,rhi))
    def fills(D,j,upper):
        t,rt,lo,hi,rhi = D
        z = j-pop
        good = (z>=0)&(z<=n-k)
        ix = z.clip(0,n-k)
        if upper: return np.where(good,t|lo[:,ix],N)
        return np.where(good,t|hi[:,ix],-1),np.where(good,rt|rhi[:,ix],N)
    def shat(U,L,R,um,q,v):
        # The largest-coordinate lower fill simultaneously maximizes its
        # ordinary key and minimizes its reverse key.
        return ((U<=um) | ((L>q)&(R<=v))).all(axis=1).any()

    initial = (1<<k)-1
    easy = {initial<<i for i in {0,1,(n-k)//2,n-k-1,n-k}}
    panel = set()
    for step in (1,2,3,5):
        for i in range(n):
            s = sum(1<<z for z in {(i+step*t)%n for t in range(k)})
            if s.bit_count()==k: panel.add(s)
    for i in range(1,k):
        panel.add(((1<<i)-1) | (((1<<(k-i))-1)<<(n-k+i)))
    ds = [data(sorted(easy)),data(sorted(panel-easy))]
    @lru_cache(maxsize=128)
    def ff(panelid,j,upper): return fills(ds[panelid],j,upper)

    def exhaustive(h,r,um,q,v):
        it = combinations(range(n),k)
        while chunk := list(islice(it,64)):
            if monotonic()>deadline: raise TimeCut
            D = data([sum(1<<i for i in s) for s in chunk])
            if shat(fills(D,h,True),*fills(D,r,False),um,q,v): return True
        return False

    pairs = sizeboxes = traceboxes = leaves = 0
    h = r = 0
    def visit(a,A):
        nonlocal sizeboxes,traceboxes,leaves,best,params
        if monotonic()>deadline: raise TimeCut
        u = unrank(n,h,a)
        q = shadow_end(u,h,r)
        need = max(1,best+1-A)
        if need > comb(n,r)-le(r,q):
            sizeboxes += 1
            return
        v = kth_reverse_survivor(n,r,q,need)
        Q = shadow_end(unrank(n,h,A),h,r)
        # For every size-improving family in the interval, upper members up
        # to u and lower members with ordinary key > Q and reverse key <= v
        # are mandatory. One shattered probe rejects the whole interval.
        for i in range(2):
            if shat(ff(i,h,True),*ff(i,r,False),u,Q,v):
                traceboxes += 1
                return
        if a<A:
            m=(a+A)//2
            visit(a,m); visit(m+1,A)
            return
        leaves += 1
        if exhaustive(h,r,u,Q,v): return
        lo,hi = need,comb(n,r)-le(r,Q)+1
        while hi-lo>1:
            m=(hi+lo)//2
            if exhaustive(h,r,u,Q,kth_reverse_survivor(n,r,Q,m)): hi=m
            else: lo=m
        v=kth_reverse_survivor(n,r,Q,lo)
        best,params = a+lo,(h,r,a,le(r,v))
        print("IMPROVEMENT",n,d,best,best-bound,params,
              "last upper mask, last shadow mask, last reverse lower mask",u,Q,v,flush=True)

    try:
        for h in range(2,n):
            H = comb(n,h)
            A = min(H,comb(h+d,h)-1) if h>=k and h+d<=n else H
            for r in range(1,h):
                # LYM excludes even mixed families when both ranks are too small.
                if max(H,comb(n,r))<=best: continue
                pairs += 1
                visit(1,A)
    except TimeCut:
        print("PARTIAL two ranks",n,d,"at ranks",h,r,"pairs started",pairs,
              "size/trace boxes, exact leaves",sizeboxes,traceboxes,leaves,
              "best so far",best,params,flush=True)
        return False
    print("SHARP two ranks",n,d,"bound,best,excess",(bound,best,best-bound),
          "best (h,r,upper length,reverse lower length)",params,
          "rank pairs after LYM, size boxes, trace boxes, exhaustive leaves",
          (pairs,sizeboxes,traceboxes,leaves),flush=True)
    return True

end = monotonic()+272
jobs = [(10,4),(14,4),(14,5),(14,6),(16,4),(16,7),(20,4),(20,6),
        (24,4),(28,4),(18,8),(20,9),(24,6),(28,5)]
for n,d in jobs:
    if monotonic()>end or not search(n,d,end): break
```
