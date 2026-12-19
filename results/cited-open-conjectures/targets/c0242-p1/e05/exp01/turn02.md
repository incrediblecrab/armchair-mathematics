```python
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, gcd, isqrt
from time import monotonic
import numpy as np

end = monotonic() + 265
L = 32767
isp = bytearray(b"\1")*(L+1)
isp[:2] = b"\0\0"
for p in range(2, isqrt(L)+1):
    if isp[p]:
        isp[p*p::p] = bytes((L-p*p)//p+1)
base = {}
for p in range(2,L+1):
    if isp[p]:
        q = p
        while q <= L:
            base[q] = p
            q *= p
Q = sorted(base)
gap = np.diff(Q)
sizes = []
for n in range(8193,L+1,2):
    if isp[n] or isp[n-2]:
        continue
    i,j = bisect_right(Q,n//2),bisect_right(Q,n)
    g = max(n-Q[j-1],int(gap[i:j-1].max()),Q[i]-(n+1)//2)
    if g in (34,36):
        sizes.append((g,n))
sizes.sort()
print("queued:", [(g,len(v),min(v),max(v)) for g in (34,36)
                  if (v := [n for h,n in sizes if h==g])], flush=True)

class StopSize(Exception):
    pass

def clock():
    if monotonic() >= end:
        raise StopSize("time")

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def submod(ws,p):
    x = np.empty(1<<len(ws), dtype=np.int64)
    y = np.empty_like(x)
    x[0] = y[0] = 0
    for i,(a,b) in enumerate(ws):
        t = 1<<i
        x[t:2*t] = (x[:t]+a)%p
        y[t:2*t] = (y[:t]+b)%p
    return x,y

def row(r,p):
    @lru_cache(None)
    def w(k):
        j = min(k,r-k)
        a = comb(r,j)%p
        if k&1:
            a = -a
        return a%p, (a*(r-2*k)**2)%p
    return w

def extend(states,lo,r,p,T,U):
    w = row(r,p)
    ws = [w(k) for k in range(lo,r+1)]
    g = len(ws)
    l = min(g,19,(g+len(states).bit_length()-1)//2)
    if g-l > 19 or len(states)*(1<<(g-l)) > 25000000:
        raise StopSize(("join work",r,p,len(states),g))
    a,b = submod(ws[:l],p)
    keys = a*p+b
    perm = np.argsort(keys)
    keys = keys[perm]
    c,d = submod(ws[l:],p)
    batch = max(1,65536//len(c))
    out = []
    for pos in range(0,len(states),batch):
        clock()
        group = states[pos:pos+batch]
        targets = []
        for m in group:
            x,y = T,U
            for k in bits(m):
                a,b = w(k)
                x -= a
                y -= b
            targets.append((x%p,y%p))
        x,y = np.array(targets,dtype=np.int64).T
        want = (((x[:,None]-c)%p)*p + (y[:,None]-d)%p).ravel()
        left = np.searchsorted(keys,want)
        hit = np.flatnonzero(keys[np.minimum(left,len(keys)-1)]==want)
        right = np.searchsorted(keys,want[hit],side="right")
        if len(out)+int(np.sum(right-left[hit])) > 150000:
            raise StopSize(("join output",r,p))
        for idx,bound in zip(hit.tolist(),right.tolist()):
            h,z = divmod(idx,len(c))
            parent = group[h] | (z<<(lo+l))
            for j in range(int(left[idx]),bound):
                out.append(parent | (int(perm[j])<<lo))
    return out

def weak_filter(states,r,p,T,U):
    w = row(r,p)
    mask = (1<<(r+1))-1
    @lru_cache(None)
    def good(m):
        x,y = T,U
        for k in bits(m):
            a,b = w(k)
            x -= a
            y -= b
        return x%p == y%p == 0
    return [m for m in states if good(m & mask)]

def pairlist(ws):
    tab = [(0,0)]
    for a,b in ws:
        tab += [(x+a,y+b) for x,y in tab]
    return tab

def finish(n,states,lo,T,U):
    s = n//2
    W = [1]
    for k in range(s):
        W.append((-W[-1]*(n-k))//(k+1))
    V = [x*(n-2*k)**2 for k,x in enumerate(W)]
    assert sum(W)==2*T and sum(V)==2*U
    scale = gcd(*W[lo:]) or 1
    tail = [(x//scale,y//scale) for x,y in zip(W[lo:],V[lo:])]
    g = len(tail)
    l = min(g,19,(g+len(states).bit_length()-1)//2)
    if g-l>19 or len(states)*(1<<(g-l))>12000000:
        raise StopSize(("integer join",len(states),g))
    left = defaultdict(list)
    for i,(a,b) in enumerate(pairlist(tail[:l])):
        left[a].append((i,b))
    right = pairlist(tail[l:])
    m0 = 0
    hits = []
    for m in states:
        clock()
        ks = list(bits(m))
        x = T-sum(W[k] for k in ks)
        if x%scale:
            continue
        x //= scale
        y = U-sum(V[k] for k in ks)
        for j,(a,b) in enumerate(right):
            matches = left.get(x-a,())
            m0 += len(matches)
            for i,c in matches:
                if scale*(b+c)==y:
                    hits.append(m | (i<<lo) | (j<<(lo+l)))
    return m0,hits

def windows(n,m):
    low = [1-((m>>k)&1) for k in range(n//2+1)]
    F = low + [1-y for y in reversed(low)]
    v = [0]*4
    a = 1
    for j in range(n-2):
        for h in range(4):
            v[h] += a*F[h+j]
        if j<n-3:
            a = (-a*(n-3-j))//(j+1)
    return v

def search(n):
    s = n//2
    e = (-1 if s&1 else 1)*comb(n-1,s)
    assert e%2==0 and (e*n)%(2*(n-2))==0
    T,U = e//2,-(e*n//(2*(n-2)))
    stages = Q[bisect_right(Q,s):bisect_right(Q,n)][::-1]
    i,lo = 0,1
    states = [0]
    peak = 1
    while i<len(stages):
        clock()
        q = stages[i]
        # Fuse a weak modulus with the next row when the joint width is
        # small. Check both congruences before accepting any extension.
        pending = []
        while base[q]<=13 and i+1<len(stages) and n-stages[i+1]+1-lo<=36:
            pending.append(q)
            i += 1
            q = stages[i]
        r,p = n-q,base[q]
        states = extend(states,lo,r,p,T%p,U%p)
        for v in pending:
            b = base[v]
            states = weak_filter(states,n-v,b,T%b,U%b)
        lo = r+1
        peak = max(peak,len(states))
        if not states:
            return peak,0,s+1-lo,False,0,[]
        i += 1
    m0,hits = finish(n,states,lo,T,U)
    return peak,len(states),s+1-lo,states==[0],m0,hits

counts = defaultdict(Counter)
exceptions = []
last = {}
for g,n in sizes:
    try:
        peak,parents,free,just_threshold,m0,hits = search(n)
    except StopSize as exc:
        exceptions.append((g,n,exc.args[0]))
        if monotonic()>=end:
            break
        continue
    z = counts[g]
    z["completed"] += 1
    z["empty before center"] += parents==0
    z["threshold only prefix"] += just_threshold
    z["terminal prefixes"] += parents
    z["terminal assignments"] += parents << free
    z["M0 zeros"] += m0
    z["joint zeros"] += len(hits)
    z["max prefix count"] = max(z["max prefix count"],peak)
    last[g] = n
    if m0:
        print("integer M0 survivors:",n,m0,"joint:",len(hits),flush=True)
    if hits:
        for m in hits:
            v = windows(n,m)
            assert v == [0]*4
            print("COUNTEREXAMPLE:",n,"lower zero indices:",list(bits(m)),
                  "windows:",v,flush=True)
        break
    if z["completed"]%50==0:
        print("progress",g,n,dict(z),flush=True)
print("completed totals and last size:",[(g,last[g],dict(z)) for g,z in counts.items()])
print("not completed (not exclusions):",exceptions)
```
