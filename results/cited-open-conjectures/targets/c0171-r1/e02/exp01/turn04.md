```python
from functools import cache
from itertools import groupby
from math import isqrt
from collections import Counter
from time import monotonic
import signal

B = 1 << 48

@cache
def inv(d):
    x = isqrt(B*B//d)
    return x, x + (x*x*d != B*B)

@cache
def q(d,e):
    if d == e:
        return 0
    a,A = inv(d)
    b,C = inv(e)
    return (max(A-b,C-a)**2+B-1)//B

@cache
def tmax(b,h,p,D,L):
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
        cand = ((L,tmax(b,h,p,D,L)) for L in range(L0,3+(U-1)//B))
    return [(L,t) for L,t in cand if t>=0 and upper(groups,p,b,t,f)>(L-2)*B]

def exact_profile(ds,p,b,cand,stats):
    stats["individual profiles"] += 1
    D,h = ds[0],len(ds)
    groups = [(d,len(tuple(g))) for d,g in groupby(ds)]
    supply = sum(ds[1:D+1])+2*max(0,D-h+1)
    pack = 2+sum(d-2 for d in ds[::1+D*D])
    cap = sum(i*j*q(d,e) for a,(d,i) in enumerate(groups)
              for e,j in groups[a+1:])

    @cache
    def rankcap(r):
        # Extend the partition into direct-edge components, merging
        # components if needed, to have rank exactly r. For each sorted
        # block-size sequence the greatest sum of min(degree, size-1)
        # pairs large degrees with large blocks, by the exchange inequality.
        @cache
        def go(i,left,top):
            if not left:
                return 0
            return max((sum(min(ds[j],a) for j in range(i,i+a+1))
                        + go(i+a+1,left-a,a)
                        for a in range(1,min(top,left,h-i-1)+1)),
                       default=-10**8)
        return go(0,r,r)//2

    def anchor_bound(L,t,u):
        # Remove all p pendant threads. In the remaining graph H, at most
        # u leaves of any spanning tree disappear when pendant threads
        # are restored, where u is the number of distinct pendant anchors.
        # A star of degree x>=2 at an anchor loses at most u-1 leaves:
        # its center cannot be a leaf of the extending spanning tree.
        k = L-p
        if u<h and ds[u]>u+k:
            return None
        left = p
        assigned = []
        for i,d in enumerate(ds):
            a = max(1,d-max(1,u+k-1)) if i<u else 0
            if a>d-(h>1):
                return None
            left -= a
            assigned.append(a)
        if left<0:
            return None
        # Moving an anchor from a lower-degree vertex to an unmarked
        # higher-degree one preserves the constraints above. Under fixed
        # anchors, fill remaining pendant slots highest-degree first.
        # This gives the componentwise largest sorted list of pendant
        # degrees attainable in this relaxation.
        for i in range(u):
            a = min(left,ds[i]-(h>1)-assigned[i])
            assigned[i] += a
            left -= a
        if left:
            return None
        U,slots,rem = 0,2*t,[]
        for d,a in zip(ds,assigned):
            n = d-a
            z = min(slots,n)
            slots -= z
            U += a*q(d,1)+z*q(d,2)
            if n>z:
                if rem and rem[-1][0]==d:
                    rem[-1][1] += n-z
                else:
                    rem.append([d,n-z])
        assert not slots
        i,j,direct = 0,len(rem)-1,0
        while i<j:
            z = min(rem[i][1],rem[j][1])
            direct += z*q(rem[i][0],rem[j][0])
            rem[i][1] -= z
            rem[j][1] -= z
            i += not rem[i][1]
            j -= not rem[j][1]
        # Both relaxed bounds increase when exchanging a lower-degree
        # pendant for a higher-degree pendant. For the direct-pairing
        # bound this follows by swapping their partners. For the global
        # direct cap it follows from q(d,1)-q(d,2) increasing with d.
        return U+min(direct,cap)

    for L,lim in cand:
        if L<pack or sum(d+D-1-L for d in ds[1:] if d+D-2>L)>supply:
            continue
        for u in range(int(p>0),min(h,p)+1):
            t = lim
            while t>=0:
                U = anchor_bound(L,t,u)
                if U is None or U<=(L-2)*B:
                    break
                r = min(h-1,h-1+L-p-t)
                if r>=0 and b-t<=rankcap(r):
                    rankcap.cache_clear()
                    return (ds,p,L,u,t,(U-(L-2)*B)*10**6//B)
                stats["direct-rank rejections"] += 1
                t -= 1
    rankcap.cache_clear()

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
                    hole = exact_profile((D,),p,b,cand,stats)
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
                        return exact_profile(ds,p,b,candidates,stats)
                    for d in range(min(top,total-(k-1)*f),(total+k-1)//k-1,-1):
                        hole = descend(prefix+(d,),k-1,total-d,d,f,candidates)
                        if hole:
                            return hole
                for f in range(f0,(s-D)//(h-1)+1):
                    hole = descend((D,),h-2,s-D-f,D,f,cand)
                    if hole:
                        return stats,hole
    return stats,None

def stop(*_):
    raise TimeoutError

signal.signal(signal.SIGALRM,stop)
signal.alarm(265)
start,last = monotonic(),40
try:
    for m in range(41,121):
        stats,hole = layer(m)
        print("m",m,dict(stats),"seconds",round(monotonic()-start,2),flush=True)
        if hole:
            print("First unresolved: (degrees, pendants, candidate max leaves,"
                  " distinct pendant anchors, split branch threads,"
                  " upper excess in millionths)",hole,flush=True)
            break
        last = m
except TimeoutError:
    print("Interrupted layer not counted.",flush=True)
finally:
    signal.alarm(0)
    print("Fully certified through",last,"core edges.",flush=True)
```
