```python
from collections import Counter
from functools import cache
from itertools import groupby
from math import isqrt
from time import monotonic
import signal

B = 1 << 48

@cache
def inv(d):
    k = isqrt(B*B//d)
    return k, k + (k*k*d != B*B)

@cache
def q(d,e):
    if d == e:
        return 0
    a,A = inv(d)
    b,C = inv(e)
    return (max(A-b,C-a)**2+B-1)//B

@cache
def bonus(d):
    # Upper bound on q_exact(d,1)-q_exact(d,2), in units of 1/B.
    return q(d,1) - max(0,inv(2)[0]-inv(d)[1])**2//B

@cache
def cost(d,e):
    # Replacing two split incidences by one direct edge subtracts
    # exactly 2(1/sqrt(2)-1/sqrt(d))(1/sqrt(2)-1/sqrt(e)).
    a = max(0,inv(2)[0]-inv(d)[1])
    b = max(0,inv(2)[0]-inv(e)[1])
    return 2*a*b//B

@cache
def split_limit(b,h,p,D,L):
    z = max(0,b-h+1-L+p)
    if not z:
        return b
    r = (1+isqrt(1+8*z))//2
    r += r*(r-1) < 2*z
    return b-z-max(r,(2*z+D-2)//(D-1))

def extreme(k,s,D,f):
    if not k:
        assert not s
        return ()
    if D == f:
        assert s == k*f
        return ((f,k),)
    a,r = divmod(s-k*f,D-f)
    return ((D,a),(f+r,bool(r)),(f,k-a-bool(r)))

def upper(groups,p,b,t,f):
    c,t,U = b-t,2*t,0
    for d,n in groups:
        a = n*d
        i = min(p,a)
        p -= i
        j = min(t,a-i)
        t -= j
        k = min(c,a-i-j)
        c -= k
        U += i*q(d,1)+j*q(d,2)+k*q(d,f)
    return U

def viable(groups,p,b,h,D,f,cand=None):
    if cand is None:
        L0 = max(p,D)
        U = upper(groups,p,b,b,f)
        if U <= (L0-2)*B:
            return []
        cand = ((L,split_limit(b,h,p,D,L)) for L in range(L0,3+(U-1)//B))
    return [(L,t) for L,t in cand if t>=0 and upper(groups,p,b,t,f)>(L-2)*B]

def partitions(h,r,e,top):
    # A direct-edge graph of rank <= r fits in clique blocks of total
    # rank exactly r (merge components). Singleton blocks need no storage.
    if r == 0:
        if e <= 0:
            yield ()
        return
    top = min(top,r,h-1)
    if top < 1:
        return
    k,j = divmod(r,top)
    if k*top*(top+1)//2+j*(j+1)//2 < e:
        return
    for a in range(top,0,-1):
        for rest in partitions(h-a-1,r-a,e-a*(a+1)//2,a):
            yield (a+1,)+rest

@cache
def block_data(block):
    # For any chosen e direct edges their penalty is >= the sum of the
    # e cheapest pairs. At each vertex retain only its d cheapest partner
    # costs: the chosen endpoint-cost list can only get cheaper under
    # this relaxation. Each actual edge was counted at both endpoints.
    pairs,ends = [],[]
    capacities = []
    for i,d in enumerate(block):
        row = sorted(cost(d,v) for j,v in enumerate(block) if i!=j)
        ends.extend(row[:d])
        pairs.extend(cost(d,v) for v in block[:i])
        capacities.append(min(d,len(block)-1))
    # How many pairs could actually be selected? The handshake bound
    # and each Erdős–Gallai cut below are upper bounds, not graphicality
    # assumptions: internal edges on the first k vertices count twice.
    M = sum(capacities)//2
    for k in range(1,len(block)):
        rest = capacities[k:]
        M = min(M,(k*(k-1)+sum(min(k,c) for c in rest)+sum(rest))//2)
    pairs.sort()
    ends.sort()
    a = b = 0
    table = [0]
    for j in range(M):
        a += pairs[j]
        b += ends[2*j]+ends[2*j+1]
        table.append(max(a,(b+1)//2))
    return tuple(table)

def submultisets(groups,k):
    if not k:
        yield (),groups
        return
    if not groups or sum(n for d,n in groups)<k:
        return
    (d,n),tail = groups[0],groups[1:]
    for a in range(min(n,k),-1,-1):
        rem = ((d,n-a),) if n>a else ()
        for chunk,left in submultisets(tail,k-a):
            yield (d,)*a+chunk,rem+left

def partition_passes(groups,h,r,e,allowance,stats):
    # Return True only for a still-unresolved allocation; False certifies
    # every block partition and every placement of the degree multiset.
    if r < 0:
        return False
    if e == 0:
        return allowance>0
    for blocks in partitions(h,r,e,r):
        caps = tuple(size-1 for size in blocks for _ in range(size))
        ds = tuple(d for d,n in groups for _ in range(n))
        if sum(min(d,c) for d,c in zip(ds,caps))<2*e:
            continue
        def visit(i,remaining,dp,previous):
            if i==len(blocks):
                return e<len(dp) and dp[e]<allowance
            future = blocks[i+1:]
            futcap = sum(s*(s-1)//2 for s in future)
            for block,left in submultisets(remaining,blocks[i]):
                if i and blocks[i]==blocks[i-1] and block>previous:
                    continue
                tbl = block_data(block)
                mx = min(e,len(dp)+len(tbl)-2)
                if mx+futcap<e:
                    continue
                new = [allowance]*(mx+1)
                for j in range(max(0,e-futcap),mx+1):
                    new[j] = min(dp[j-z]+tbl[z] for z in range(
                        max(0,j-len(dp)+1),min(j,len(tbl)-1)+1))
                if min(new)<allowance and visit(i+1,left,new,block):
                    return True
            return False
        if visit(0,groups,[0],()):
            return True
    stats["block-penalty certificates"] += 1
    return False

def individual(ds,p,b,cand,stats):
    h,D = len(ds),ds[0]
    groups = tuple((d,len(tuple(g))) for d,g in groupby(ds))
    globalcap = sum(i*j*q(d,f) for s,(d,i) in enumerate(groups)
                    for f,j in groups[s+1:])
    supply = sum(ds[1:D+1])+2*max(0,D-h+1)
    pack = 2+sum(d-2 for d in ds[::1+D*D])
    base = sum(d*q(d,2) for d in ds)
    stats["profiles"] += 1
    for L,lim in cand:
        threshold = (L-2)*B
        if L<pack or sum(d+D-1-L for d in ds[1:] if d+D-2>L)>supply:
            continue
        for u in range(int(p>0),min(h,p)+1):
            K = u+L-p
            if u<h and ds[u]>K:
                continue
            pend = [max(1,d-max(1,K-1)) if i<u else 0 for i,d in enumerate(ds)]
            left = p-sum(pend)
            if left<0 or any(a>d-(h>1) for a,d in zip(pend,ds)):
                continue
            for i in range(u):
                z = min(left,ds[i]-(h>1)-pend[i])
                pend[i] += z
                left -= z
            if left:
                continue
            allowance = base+sum(a*bonus(d) for d,a in zip(ds,pend))-threshold
            if allowance<=0:
                continue
            external = sum(a*q(d,1) for a,d in zip(pend,ds))
            for t in range(lim,-1,-1):
                slots,U,rem = 2*t,external,[]
                for d,a in zip(ds,pend):
                    z = min(slots,d-a)
                    slots -= z
                    U += z*q(d,2)
                    if d>a+z:
                        rem.append([d,d-a-z])
                assert slots==0
                i,j,direct = 0,len(rem)-1,0
                while i<j:
                    z = min(rem[i][1],rem[j][1])
                    direct += z*q(rem[i][0],rem[j][0])
                    rem[i][1] -= z
                    rem[j][1] -= z
                    i += not rem[i][1]
                    j -= not rem[j][1]
                if U+min(direct,globalcap)<=threshold:
                    break
                r,e = min(h-1,h-1+L-p-t),b-t
                if partition_passes(groups,h,r,e,allowance,stats):
                    return ds,p,L,u,t,r,e

def layer(m):
    stats = Counter()
    for p in range(m+1):
        s,b = 2*m-p,m-p
        for h in range(1,min(s//3,b+1)+1):
            for D in range((s+h-1)//h,s-3*(h-1)+1):
                if p*q(D,1)+2*b*q(D,2)<=(max(p,D)-2)*B:
                    continue
                f0 = max(3,s-(h-1)*D)
                root = ((D,1),)+extreme(h-1,s-D,D,f0)
                cand = viable(root,p,b,h,D,f0)
                if not cand:
                    continue
                if h==1:
                    hole = individual((D,),p,b,cand,stats)
                    if hole:
                        return stats,hole
                    continue
                def descend(prefix,k,total,top,f,candidates):
                    ext = extreme(k,total,top,f)
                    G = tuple((d,1) for d in prefix)+ext+((f,1),)
                    candidates = viable(G,p,b,h,D,f,candidates)
                    if not candidates:
                        return
                    if k<=1 or total in (k*f,k*top):
                        ds = prefix+tuple(d for d,n in ext for _ in range(n))+(f,)
                        return individual(ds,p,b,candidates,stats)
                    for d in range(min(top,total-(k-1)*f),(total+k-1)//k-1,-1):
                        z = descend(prefix+(d,),k-1,total-d,d,f,candidates)
                        if z:
                            return z
                for f in range(f0,(s-D)//(h-1)+1):
                    hole = descend((D,),h-2,s-D-f,D,f,cand)
                    if hole:
                        return stats,hole
    return stats,None

def stop(*_):
    raise TimeoutError

signal.signal(signal.SIGALRM,stop)
signal.alarm(265)
start,last = monotonic(),46
try:
    for m in range(47,101):
        stats,hole = layer(m)
        print("m",m,dict(stats),"seconds",round(monotonic()-start,2),flush=True)
        if hole:
            print("First unresolved: degrees, p, L, anchors, split branch threads,"
                  " direct-rank limit, direct edges:",hole,flush=True)
            break
        last = m
except TimeoutError:
    print("Interrupted layer not counted.",flush=True)
finally:
    signal.alarm(0)
    print("Fully certified through",last,"core edges.",flush=True)
```
