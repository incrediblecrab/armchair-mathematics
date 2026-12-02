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
    x = isqrt(B*B // d)
    return x, x + (x*x*d != B*B)

@cache
def q(d, e):
    if d == e:
        return 0
    x, X = inv(d)
    y, Y = inv(e)
    return (max(X-y, Y-x)**2 + B-1)//B

@cache
def split_limit(b, h, p, D, L):
    # Direct edges form a simple graph of rank rho. Prioritizing them
    # in a branch spanning tree leaves at least p+t-(h-1-rho) leaves
    # when t branch threads are nonsingle. Thus direct nullity >= z.
    z = max(0, b-h+1-(L-p))
    if not z:
        return b
    r = (1 + isqrt(1+8*z))//2
    r += r*(r-1) < 2*z
    # Each nontrivial direct component of order v has at most
    # min(v(v-1)/2,Dv/2) <= (D+1)(v-1)/2 edges.
    r = max(r, (2*z+D-2)//(D-1))
    return b-z-r

def extreme(k, s, D, f):
    if not k:
        assert not s
        return ()
    if D == f:
        assert s == k*f
        return ((f,k),)
    a, r = divmod(s-k*f, D-f)
    return (((D,a),) if a else ()) + (((f+r,1),) if r else ()) + (
        ((f,k-a-bool(r)),) if k-a-bool(r) else ())

def upper(groups, p, b, t, f):
    # Charge each direct edge only at its higher-degree end, at q(d,f).
    # In descending stub degree assign p pendant, 2t split, b-t charged
    # direct, and then zero slots. The three cumulative top-k sums have
    # weights q(d,1)-q(d,2), q(d,2)-q(d,f), and q(d,f) (exact q here).
    # For each weight g, d*g(d) is convex and g is increasing on d>=f.
    # Top-k sum = min_y k*y + sum_d max(0,d*g(d)-d*y) over vertices.
    # Every summand is convex in d, so concentrating unfixed degrees at
    # the two extremes upper-bounds all profiles with that same sum.
    t, c, U = 2*t, b-t, 0
    for d, n in groups:
        a = n*d
        i = min(p,a)
        p -= i
        a -= i
        j = min(t,a)
        t -= j
        k = min(c,a-j)
        c -= k
        U += i*q(d,1) + j*q(d,2) + k*q(d,f)
    return U

def viable(groups, p, b, h, D, f, candidates=None):
    if candidates is None:
        L0 = max(p,D)
        U = upper(groups,p,b,b,f)
        if U <= (L0-2)*B:
            return []
        candidates = ((L,split_limit(b,h,p,D,L))
                      for L in range(L0,3+(U-1)//B))
    return [(L,t) for L,t in candidates
            if t >= 0 and upper(groups,p,b,t,f) > (L-2)*B]

def exact_profile(ds, p, candidates, stats, holes):
    stats["individual profiles"] += 1
    D, h = ds[0], len(ds)
    groups = [(d,len(tuple(g))) for d,g in groupby(ds)]
    supply = sum(ds[1:D+1]) + 2*max(0,D-h+1)
    pack = 2 + sum(d-2 for d in ds[::1+D*D])
    cap = sum(i*j*q(d,e) for a,(d,i) in enumerate(groups)
              for e,j in groups[a+1:])
    for L,t in candidates:
        if L < pack:
            continue
        if sum(d+D-1-L for d in ds[1:] if d+D-2>L) > supply:
            continue
        # Relax adjacency, but retain the degree multiset. The maximal
        # defect matches the largest external inverse-square-root to the
        # smallest eligible stub value (exchange two partners). First
        # place pendants, then split stubs, then pair direct stubs from
        # opposite ends. Splitting any additional direct edge increases
        # the relaxed objective, so the upper limit on t suffices.
        left, slots, external, rem = p, 2*t, 0, []
        for d,n in groups:
            a = min(left, n*(d-(h>1)))
            left -= a
            k = n*d-a
            rem.append([d,k])
            external += a*q(d,1)
        if left:
            continue
        for g in rem:
            a = min(slots,g[1])
            slots -= a
            g[1] -= a
            external += a*q(g[0],2)
        assert not slots
        i, j, direct = 0, len(rem)-1, 0
        while i < j:
            a = min(rem[i][1],rem[j][1])
            direct += a*q(rem[i][0],rem[j][0])
            rem[i][1] -= a
            rem[j][1] -= a
            i += not rem[i][1]
            j -= not rem[j][1]
        U = external + min(direct,cap)
        if U > (L-2)*B:
            holes.append((ds,p,L,t,(U-(L-2)*B)*10**6//B))
            return

def layer(m):
    stats, holes = Counter(), []
    for p in range(m+1):
        s, b = 2*m-p, m-p
        for h in range(1,min(s//3,b+1)+1):
            for D in range((s+h-1)//h,s-3*(h-1)+1):
                if p*q(D,1)+2*b*q(D,2) <= (max(p,D)-2)*B:
                    continue
                f0 = max(3,s-(h-1)*D)
                root = ((D,1),) + extreme(h-1,s-D,D,f0)
                cand = viable(root,p,b,h,D,f0)
                if not cand:
                    continue
                stats["coarse groups surviving"] += 1
                if h == 1:
                    exact_profile((D,),p,cand,stats,holes)
                    continue

                def descend(prefix,k,total,top,f,candidates):
                    ext = extreme(k,total,top,f)
                    G = tuple((d,1) for d in prefix) + ext + ((f,1),)
                    candidates = viable(G,p,b,h,D,f,candidates)
                    if not candidates:
                        return
                    if k <= 1 or total in (k*f,k*top):
                        ds = prefix + tuple(d for d,n in ext for _ in range(n)) + (f,)
                        exact_profile(ds,p,candidates,stats,holes)
                        return
                    for d in range(min(top,total-(k-1)*f),(total+k-1)//k-1,-1):
                        descend(prefix+(d,),k-1,total-d,d,f,candidates)
                        if len(holes) >= 6:
                            return

                for f in range(f0,(s-D)//(h-1)+1):
                    descend((D,),h-2,s-D-f,D,f,cand)
                    if len(holes) >= 6:
                        return stats,holes
    return stats,holes

def stop(*_):
    raise TimeoutError

signal.signal(signal.SIGALRM,stop)
signal.alarm(265)
start, last = monotonic(), 26
try:
    for m in range(27,121):
        stats, holes = layer(m)
        print("m",m,dict(stats),"unresolved",len(holes),
              "seconds",round(monotonic()-start,2),flush=True)
        if holes:
            print("First unresolved (degrees, pendants, candidate L, maximum"
                  " split branch threads, upper excess in millionths):",
                  holes,flush=True)
            break
        last = m
except TimeoutError:
    print("Interrupted layer not counted.",flush=True)
finally:
    signal.alarm(0)
    print("Every irregular core and every single-edge mask exhausted through",
          last,"core edges.",flush=True)
```
