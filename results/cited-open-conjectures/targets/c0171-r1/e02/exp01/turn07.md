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
    return q(d,1)-max(0,inv(2)[0]-inv(d)[1])**2//B

@cache
def cost(d,e):
    return 2*max(0,inv(2)[0]-inv(d)[1])*max(0,inv(2)[0]-inv(e)[1])//B

def c2(n):
    return n*(n-1)//2

@cache
def cherries(v,e):
    # Maximum sum of choose(degree,2) on v vertices and e simple edges.
    # In a maximizer a transfer from a smaller to a larger degree cannot
    # improve it. Hence a maximum-degree vertex is universal unless there
    # is an isolate: any missed nonisolate supplies a transferable edge
    # at one of its neighbors. Delete an isolate or universal vertex.
    if e == 0:
        return 0
    if e == c2(v):
        return v*c2(v-1)
    ans = cherries(v-1,e) if e<=c2(v-1) else -1
    if e>=v-1:
        z = e-v+1
        ans = max(ans,cherries(v-1,z)+2*z+c2(v-1))
    return ans

@cache
def rankok(g,D,u,k):
    for a in range(k+1):
        w = max(0,u+a-2)
        if g <= min(w*(w+1),w*D)//2+(k-a)*(D-1)+c2(a):
            return True
    return False

@cache
def tmax(b,h,p,D,L):
    z = max(0,b-h+1-L+p)
    if not z:
        return b
    r = (1+isqrt(1+8*z))//2
    r += r*(r-1)<2*z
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
        if U<=(L0-2)*B:
            return []
        cand = ((L,tmax(b,h,p,D,L)) for L in range(L0,3+(U-1)//B)
                if rankok(b-h+1,D,min(p,h),L-p))
    return [(L,t) for L,t in cand if t>=0 and upper(groups,p,b,t,f)>(L-2)*B]

def edgecap(caps):
    M = sum(caps)//2
    for k in range(1,len(caps)):
        rest = caps[k:]
        M = min(M,(k*(k-1)+sum(min(k,c) for c in rest)+sum(rest))//2)
    return M

def partitions(h,r,e,top):
    if not r:
        if e<=0:
            yield ()
        return
    top = min(top,r,h-1)
    if top<1:
        return
    k,j = divmod(r,top)
    if k*c2(top+1)+c2(j+1)<e:
        return
    for a in range(top,0,-1):
        for rest in partitions(h-a-1,r-a,e-c2(a+1),a):
            yield (a+1,)+rest

@cache
def blockdata(block):
    pairs,ends = [],[]
    for i,d in enumerate(block):
        row = sorted(cost(d,v) for j,v in enumerate(block) if i!=j)
        ends.extend(row[:d])
        pairs.extend(cost(d,v) for v in block[:i])
    pairs.sort()
    ends.sort()
    a = b = 0
    table = [0]
    for j in range(edgecap([min(d,len(block)-1) for d in block])):
        a += pairs[j]
        b += ends[2*j]+ends[2*j+1]
        table.append(max(a,(b+1)//2))
    return table

def subgroups(gs,k):
    if not k:
        yield (),gs
    elif gs and sum(n for d,n in gs)>=k:
        (d,n),tail = gs[0],gs[1:]
        for a in range(min(n,k),-1,-1):
            rem = ((d,n-a),) if n>a else ()
            for chunk,left in subgroups(tail,k-a):
                yield (d,)*a+chunk,rem+left

def partition_passes(ds,gs,r,e,allow):
    if r<0:
        return False
    if not e:
        return allow>0
    for blocks in partitions(len(ds),r,e,r):
        caps = (s-1 for s in blocks for _ in range(s))
        if sum(min(d,c) for d,c in zip(ds,caps))<2*e:
            continue
        def visit(i,remaining,dp,prev):
            if i==len(blocks):
                return e<len(dp) and dp[e]<allow
            fut = sum(c2(s) for s in blocks[i+1:])
            for block,left in subgroups(remaining,blocks[i]):
                if i and blocks[i]==blocks[i-1] and block>prev:
                    continue
                tbl = blockdata(block)
                mx = min(e,len(dp)+len(tbl)-2)
                if mx+fut<e:
                    continue
                new = [allow]*(mx+1)
                for j in range(max(0,e-fut),mx+1):
                    new[j] = min(dp[j-z]+tbl[z] for z in range(
                        max(0,j-len(dp)+1),min(j,len(tbl)-1)+1))
                if min(new)<allow and visit(i+1,left,new,block):
                    return True
            return False
        if visit(0,gs,[0],()):
            return True
    return False

def contacts_possible(ds,p,u,L,t,e,allow):
    # In H (pendant threads removed), set w_i=d_i-p_i+[p_i>0].
    # An extending tree T gives at least p+2-u leaves plus the sum of
    # (deg_T-1) at anchors and (deg_T-2)_+ elsewhere. For two centers
    # retaining both stars costs at most (common+[adjacent]-1)_+ edges.
    # Thus if w_i+w_j>K+2 that pair needs w_i+w_j-K-1 contacts.
    K,extra = L-p+u,p-u
    f = ds[-1]
    c0 = cost(f,f)
    if e*c0>=allow:
        return False
    base = certain = 0
    for i,d in enumerate(ds):
        j = i+1
        for a in ds[:i]:
            base += max(0,a+d-K-2)
            certain += a+d-extra>K+2
        if j<2 or (j<len(ds) and ds[j]==d):
            continue
        # Excess pendants decrease the sum of positive parts by at most
        # (j-1)*extra. Pairs counted as certain retain their extra unit.
        need = max(0,base-(j-1)*extra)+certain
        if not need:
            continue
        inside = min(e,c2(j))
        premium = cost(d,d)-c0
        if premium:
            inside = min(inside,(allow-1-e*c0)//premium)
        # Sum common-neighbor counts over the chosen pairs, grouped by
        # their common neighbor. A nonsingle branch thread supplies at
        # most one common neighbor. Inside the chosen set use the exact
        # simple-graph maximum, not the product of two independent caps.
        outside = sum(c2(min(v,j)) for v in ds[j:])
        if need>cherries(j,inside)+inside+outside+t:
            return False
    return True

def individual(ds,p,b,cand,stats):
    stats["profiles"] += 1
    h,D = len(ds),ds[0]
    gs = tuple((d,len(tuple(it))) for d,it in groupby(ds))
    directcap = sum(i*j*q(d,f) for s,(d,i) in enumerate(gs) for f,j in gs[s+1:])
    supply = sum(ds[1:D+1])+2*max(0,D-h+1)
    pack = 2+sum(d-2 for d in ds[::1+D*D])
    base = sum(d*n*q(d,2) for d,n in gs)
    ranks,weights = [0],[0]
    def residual_rank(c):
        w = max(0,c-2)
        while len(ranks)<=w:
            j = len(ranks)
            v = j+2
            caps = [min(d,v-1) for d in ds[:v]]+[2]*max(0,v-h)
            weights.append(max(0,edgecap(caps)-v+1))
            ranks.append(max(ranks[j-a]+weights[a] for a in range(1,j+1)))
        return ranks[w]
    for L,lim in cand:
        threshold,k = (L-2)*B,L-p
        if L<pack or sum(d+D-1-L for d in ds[1:] if d+D-2>L)>supply:
            continue
        for u in range(int(p>0),min(h,p)+1):
            K = u+k
            if (u<h and ds[u]>K) or not rankok(b-h+1,D,u,k):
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
            allow = base+sum(a*bonus(d) for a,d in zip(pend,ds))-threshold
            if allow<=0:
                continue
            ext = sum(a*q(d,1) for d,a in zip(ds,pend))
            for t in range(lim,-1,-1):
                e = b-t
                slots,U,rem = 2*t,ext,[]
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
                if U+min(direct,directcap)<=threshold:
                    break
                if not contacts_possible(ds,p,u,L,t,e,allow):
                    stats["contact certificates"] += 1
                    # Smaller t increases e, decreases the allowed
                    # inside-edge cap from the penalty (but raises the
                    # trivial cap e). Do not assume rejection monotonic.
                    continue
                if all(sum(d-1 for d in ds[:k-a])+max(0,k-a-h)+c2(a)
                       +residual_rank(u+a)<b-h+1 for a in range(k+1)):
                    break
                r = min(h-1,h-1+k-t)
                if partition_passes(ds,gs,r,e,allow):
                    return ds,p,L,u,t,r,e
                stats["direct-block certificates"] += 1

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
start,last = monotonic(),54
try:
    ds = (9,)*7+(3,)*13
    allowance = sum(d*q(d,2) for d in ds)+8*bonus(9)-8*B
    print("Previously unresolved 55-edge case passes new necessary condition:",
          contacts_possible(ds,8,7,10,8,39,allowance),flush=True)
    for m in range(55,81):
        stats,hole = layer(m)
        print("m",m,dict(stats),"seconds",round(monotonic()-start,2),flush=True)
        if hole:
            print("Unresolved degrees, pendants, maximum leaves, anchors,"
                  " split threads, direct-rank cap, direct edges:",hole,flush=True)
            break
        last = m
except TimeoutError:
    print("Interrupted layer not counted.",flush=True)
finally:
    signal.alarm(0)
    print("Fully certified through",last,"core edges.",flush=True)
```
