```python
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, isqrt
from time import monotonic
import numpy as np

# Same two half-moments. Add a necessary center check as soon as its
# entire left block is known; this can certify emptiness before a wide gap.
deadline = monotonic() + 260
L, R = 32767, 320
prime = bytearray(b"\1")*(L+1)
prime[:2] = b"\0\0"
for p in range(2,isqrt(L)+1):
    if prime[p]:
        prime[p*p::p] = bytes((L-p*p)//p+1)
P = [p for p in range(2,L+1) if prime[p]]
base = {}
for p in P:
    q = p
    while q <= L:
        base[q] = p
        q *= p
Q = sorted(base)
gaps = np.diff(Q)
ranked = []
for n in range(8193,L+1,2):
    if prime[n] or prime[n-2]:
        continue
    i,j = bisect_right(Q,n//2),bisect_right(Q,n)
    g = max(n-Q[j-1],int(gaps[i:j-1].max()),Q[i]-(n+1)//2)
    ranked.append((g,n))
ranked.sort()
C = [[comb(r,k) for k in range(r+1)] for r in range(R+1)]

class Limited(Exception):
    pass

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def weights(r,p):
    a = [((-x if k&1 else x) % p) for k,x in enumerate(C[r])]
    return a, [v*(r-2*k)**2 % p for k,v in enumerate(a)]

def subs(a,b,p):
    x = np.empty(1<<len(a),dtype=np.int64)
    y = np.empty_like(x)
    x[0] = y[0] = 0
    for i,(u,v) in enumerate(zip(a,b)):
        h = 1<<i
        x[h:2*h] = (x[:h]+u)%p
        y[h:2*h] = (y[:h]+v)%p
    return x,y

def extend(states,side,lo,a,b,p,target):
    # Both state words mark deviations from sigma_k=(-1)^k.
    # The second word is indexed by distance from s towards the left.
    g = len(a)-lo
    groups = defaultdict(list)
    for m,c in states:
        groups[target(m,c)].append((m,c))
    l = min(g,17,(g+len(groups).bit_length()-1)//2)
    if g-l>17 or (len(groups)<<(g-l))>600000:
        raise Limited("join work")
    x,y = subs(a[lo:lo+l],b[lo:lo+l],p)
    key = x*p+y
    order = np.argsort(key)
    key = key[order]
    x,y = subs(a[lo+l:],b[lo+l:],p)
    out = []
    for (u,v),parents in groups.items():
        want = ((u-x)%p)*p + (v-y)%p
        ix = np.searchsorted(key,want)
        hit = np.flatnonzero(key[np.minimum(ix,len(key)-1)]==want)
        hi = np.searchsorted(key,want[hit],side="right")
        if len(out)+len(parents)*int(np.sum(hi-ix[hit]))>8192:
            raise Limited("join output")
        for j,h in zip(hit.tolist(),hi.tolist()):
            for z in range(int(ix[j]),h):
                ext = (int(order[z]) | (j<<l)) << lo
                if side==0:
                    out.extend((m|ext,c) for m,c in parents)
                else:
                    out.extend((m,c|ext) for m,c in parents)
    return out

def prefix_data(n,q):
    r,p = n-q,base[q]
    a,b = weights(r,p)
    if p==2:
        # v2(C(2s,s))=popcount(s). E2/E0=-n/(n-2) is a 2-adic unit.
        s = n//2
        t = u = int(s.bit_count()==1)
    else:
        t = (p+1)//2 if r==0 else 0
        u = 4%p if r==2 else 0
    mask = (1<<(r+1))-1
    @lru_cache(None)
    def rem(m):
        x,y = t,u
        for k in bits(m):
            x -= a[k]
            y -= b[k]
        return x%p,y%p
    return a,b,p,lambda m,c: rem(m & mask)

def center_data(n,p):
    # n=2p+r, r odd and r<p. Modulo p the lower half sees the whole
    # row C(r,k) at k=0..r and 2*C(r,j) at k=p+j, j=0..(r-1)/2.
    r = n-2*p
    t = r//2
    a,b = weights(r,p)
    h = [(-2*a[j])%p for j in range(t,-1,-1)]
    v = [(-2*b[j])%p for j in range(t,-1,-1)]
    # The whole signed reference row cancels in both coordinates since r is odd.
    x0 = sum(h)*((p+1)//2)%p
    y0 = sum(v)*((p+1)//2)%p
    mask = (1<<(r+1))-1
    @lru_cache(None)
    def left(m):
        x,y = x0,y0
        for k in bits(m):
            x -= a[k]
            y -= b[k]
        return x,y
    @lru_cache(None)
    def mid(c):
        return sum(h[d] for d in bits(c)),sum(v[d] for d in bits(c))
    def target(m,c):
        x,y = left(m & mask)
        z,w = mid(c)
        return (x-z)%p,(y-w)%p
    return h,v,p,target

def run(n,trace=False):
    s = n//2
    A = Q[bisect_right(Q,n-R-1):bisect_right(Q,n)][::-1]
    B = P[bisect_right(P,(n-R-1)//2):bisect_right(P,s)][::-1]
    states = [(0,0)]
    lo,co,j = 1,0,0
    weak = []
    log = []
    for q in A:
        r = n-q
        if base[q]!=q and r+1-lo>9:
            weak.append(q)
            continue
        a,b,p,f = prefix_data(n,q)
        states = extend(states,0,lo,a,b,p,f)
        for z in weak:
            _,_,_,test = prefix_data(n,z)
            states = [(m,c) for m,c in states if test(m,c)==(0,0)]
        weak.clear()
        lo = r+1
        if trace:
            log.append(("prefix",q,lo,co,len(states)))
        if not states:
            return ("prefix",q,lo,co),log
        while j<len(B) and n-2*B[j]<=r:
            p = B[j]
            h,v,p,f = center_data(n,p)
            states = extend(states,1,co,h,v,p,f)
            co = len(h)
            if trace:
                log.append(("center",p,lo,co,len(states)))
            if not states:
                return ("center",p,lo,co),log
            j += 1
        if monotonic()>=deadline:
            raise Limited("time")
    raise Limited("radius")

# Independently verify the localized targets against the two original
# integer moments, including the division by two in the flip encoding.
for n in (8195,12191,22377):
    s = n//2
    w = 1
    e0 = e2 = 0
    for k in range(s+1):
        e0 += w
        e2 += w*(n-2*k)**2
        if k<s:
            w = -w*(n-k)//(k+1)
    for q in Q[bisect_right(Q,n-R-1):bisect_right(Q,n)]:
        a,b,p,f = prefix_data(n,q)
        assert f(0,0)==((e0//2)%p,(e2//2)%p)
        for k in (0,1,n-q):
            if k<=n-q:
                z = (-1)**k*comb(n,k)
                assert a[k]==z%p and b[k]==z*(n-2*k)**2%p
    for p in P[bisect_right(P,(n-R-1)//2):bisect_right(P,s)]:
        a,b,_,f = center_data(n,p)
        assert f(0,0)==((e0//2)%p,(e2//2)%p)
        for d in (0,len(a)-1):
            k = s-d
            z = (-1)**k*comb(n,k)
            assert a[d]==z%p and b[d]==z*(n-2*k)**2%p

counts = defaultdict(Counter)
unresolved = []
done = set()
examples = {}
for i,(g,n) in enumerate(ranked):
    if monotonic()>=deadline:
        break
    try:
        witness,log = run(n,n in (8437,12191,32765))
    except Limited as exc:
        counts[g][str(exc)] += 1
        unresolved.append(n)
        continue
    done.add(n)
    counts[g]["excluded"] += 1
    counts[g]["left bits max"] = max(counts[g]["left bits max"],witness[2])
    counts[g]["center bits max"] = max(counts[g]["center bits max"],witness[3])
    if log:
        examples[n] = log
    if (i+1)%1000==0:
        print("processed",i+1,"excluded",len(done),flush=True)

print("eligible",len(ranked),"excluded by empty exact residue join",len(done),
      "attempted unfinished",len(unresolved),"not attempted",len(ranked)-len(done)-len(unresolved))
print("by maximum gap:",[(g,dict(c)) for g,c in sorted(counts.items())])
print("exact sample traces (type,Q,number of left and center bits exposed, surviving pairs):",examples)
print("first 60 unfinished:",sorted(unresolved)[:60])
missing = sorted(n for _,n in ranked if n not in done)
print("first and last sizes not excluded by THIS run:",(missing[0],missing[-1]) if missing else None)
```
