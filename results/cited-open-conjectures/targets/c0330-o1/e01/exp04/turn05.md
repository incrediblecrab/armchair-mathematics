```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic

# U,A,B are bank cliques; only A--B is absent. d=u+a+b-s.
# A double-star here is allowed as few as one private leaf on each side.
# For h components and m>=a_k, negative excess requires total bank
# surcharge sum_v(deg_bank(v)-s) <= allowance.
def allowance(a, b, d, h):
    return a*b + d + h - 2 - comb(d, 2)

def f(x):
    return x*(7-x)

# With h>=2, A--B needs u>=s-2. If all forest vertices see U, remove
# s-3 universals. Otherwise pick v missing U. It must see A and B:
# if it misses either, their missing edge has only an independent set
# of forest common neighbors. A pair in distinct components needs a
# common bank K_s, so b>=s (we order a<=b), and every forest vertex
# has nonnegative surcharge. Outside v's component, every vertex must
# share a private bank of size >=s with v and see a second bank class.
# Thus v and >=4(h-1) others each cost >=min(a,u).
# d>=a+b-2>=3 and allowance decreases with d, hence
# allowance <= h+(f(a)+f(b)-14)/2. f decreases for integers x>=4.
for small in (True,False):
    pairs=[(a,b) for a in range(1,5) for b in range(max(a,4),5)
           if (a==1)==small]
    best=max((f(a)+f(b)-14)//2 for a,b in pairs)
    unit=1 if small else 2
    # allowance - forced surcharge decreases in h, so evaluate at h=2.
    gap=2+best-unit*(1+4*(2-1))
    print("h>=2, a", "=1" if small else ">=2",
          "max allowance-minus-h",best,"min surcharge per forced vertex",unit,
          "uniform upper bound on allowance minus forced surcharge",gap)
    assert gap<0

# Check explicitly how this stronger obstruction resolves the previous
# finite aggregate survivors, without relying on any path-length heuristic.
agg=Counter()
for s in range(4,13):
    for d in range(13):
        for u in range(s+d-1):
            for a in range(1,(s+d-u)//2+1):
                b=s+d-u-a
                if u<s-2 or b<s:
                    continue
                for h in range(2,7):
                    A=allowance(a,b,d,h)
                    if A<max(0,s-u)*d:
                        continue
                    assert A<(1+4*(h-1))*min(a,u)
                    agg[h]+=1
print("previous survivors now ruled out by h:",sorted(agg.items()))

# Also test the single-double-star boundary case. Every center has an
# outer nonneighbor; a common clique uses at most one forest neighbor,
# so center surcharge >=-1. Opposite leaves have no common forest
# neighbor, hence leaf surcharge >=0. Any role omitting U then forces
# b>=s-1. The optimistic allowance must be >=-2. With h=1 this implies
# f(a)+f(b)>=8; as f<=12, a,b<=7, hence s<=8. For fixed a,b, the scan
# in u stops exactly when this necessary budget fails (d starts >=2).
def bits(x):
    while x:
        z=x&-x
        yield z.bit_length()-1
        x^=z

def link(g,i,j):
    g[i]|=1<<j
    g[j]|=1<<i

def graph(roles):
    g=[7,3,5,0,0,0,0]   # U,A,B, center L, leaves L, center R, leaves R
    for i,mask in enumerate(roles,3):
        for j in bits(mask):
            link(g,i,j)
    for x,y in ((3,4),(3,5),(5,6)):
        link(g,x,y)
    return tuple(g)

def missing(g,w):
    return [(x,y) for x in range(len(w)) for y in range(x,len(w))
            if (x!=y or w[x]>=2) and not (g[x]>>y&1)]

def clique_fn(g,w):
    @lru_cache(None)
    def omega(mask):
        if not mask:
            return 0
        bit=mask&-mask
        x=bit.bit_length()-1
        rest=mask^bit
        return max(omega(rest), (w[x] if g[x]&bit else 1)+omega(rest&g[x]))
    return omega

rolesets=(1,3,5,6,7)  # singleton private bank has no common clique with the other
sides=[(c,l,t) for c in rolesets for l in rolesets for t in (1,2)]
local=Counter()
examples=[]
first_local_fail=None
survivors=[]
for s in range(4,9):
    for b in range(s-1,8):
        for a in range(1,b+1):
            u=s-2
            while True:
                d=u+a+b-s
                A=allowance(a,b,d,1)
                if A < -2:
                    break
                local["bank choices"]+=1
                bw=tuple(sum(w for j,w in enumerate((u,a,b)) if z>>j&1)
                         for z in range(8))
                for (c,l,t),(e,r,v) in combinations_with_replacement(sides,2):
                    roles=(c,l,e,r)
                    if all(z&1 for z in roles):
                        continue
                    dc,dl,de,dr=(bw[z]-s for z in roles)
                    if min(dc,de)<-1 or min(dl,dr)<0 or dc+de+t*dl+v*dr>A:
                        continue
                    local["optimistic cost feasible"]+=1
                    g=graph(roles)
                    w=(u,a,b,1,t,1,v)
                    om=clique_fn(g,w)
                    bad=next(((i,j) for i,j in missing(g,w) if om(g[i]&g[j])<s),None)
                    if bad is None:
                        local["all local conditions"]+=1
                        survivors.append((s,u,a,b,roles,t,v,dc+de,dl,dr))
                    elif first_local_fail is None:
                        i,j=bad
                        first_local_fail=(s,u,a,b,roles,t,v,bad,om(g[i]&g[j]))
                    om.cache_clear()
                u+=1
print("one component exact structural screen:",dict(local),
      "first failure (s,u,a,b,roles,minimum leaf sizes,pair,common clique number):",
      first_local_fail,flush=True)

def split(g,w,x,y):
    rem=list(w)
    rem[x]-=1
    rem[y]-=1
    keep=[j for j,t in enumerate(rem) if t]
    ids=keep+[x,y]
    gg=[sum(1<<j for j,b in enumerate(ids) if g[a]>>b&1) for a in ids]
    link(gg,len(ids)-2,len(ids)-1)
    return tuple(gg),tuple(rem[j] for j in keep)+(1,1),ids

def word(g,w,s,k):
    full=(1<<len(g))-1
    @lru_cache(None)
    def om(mask,left):
        if not mask:
            return 0
        bit=mask&-mask
        x=bit.bit_length()-1
        rest=mask^bit
        return max(om(rest,left), (left[x] if g[x]&bit else min(1,left[x]))
                   +om(rest&g[x],left))
    @lru_cache(None)
    def dfs(last,mask,left,depth):
        if om(mask,left)<s:
            return None
        if depth==k:
            return ()
        nxt=full if last<0 else g[last]
        for x in bits(nxt):
            if left[x]:
                ll=list(left)
                ll[x]-=1
                p=dfs(x,mask&g[x],tuple(ll),depth+1)
                if p is not None:
                    return (x,)+p
        return None
    p=dfs(-1,full,w,0)
    dfs.cache_clear()
    om.cache_clear()
    return p

def ak(k):
    return (3*2**(k//2-1) if k%2==0 else 2**((k+1)//2))-2

def detailed():
    clock=monotonic()
    stats=Counter()
    first=None
    for s,u,a,b,roles,t,v,cent,cl,cr in survivors:
        d=u+a+b-s
        g=graph(roles)
        # In G+AB the leaves remain independent; a center K_s uses
        # at least s-1 nonleaves. A path thus uses <=d+3 nonleaves.
        for k in range(7,2*d+8):
            cap=k+3  # <=k path uses, one unsplit clique use, two tagged endpoints
            for L in (range(2,cap+1) if t==2 else (1,)):
                for R in (range(2,cap+1) if v==2 else (1,)):
                    if monotonic()-clock>205:
                        return "time limit",dict(stats),first
                    ll,rr=L,R
                    deficit=max(0,ak(k)-(d+2+L+R))
                    if deficit:
                        opts=[(cost,j) for j,(count,cost) in enumerate(((L,cl),(R,cr)))
                              if count==cap]
                        if not opts:
                            continue
                        j=min(opts)[1]
                        ll+=deficit*(j==0)
                        rr+=deficit*(j==1)
                    # Cheapest admissible representative of the capped sizes.
                    # Additional leaves cannot improve this excess.
                    m=d+2+ll+rr
                    excess=comb(d,2)-a*b-d-1+m//ak(k)+cent+ll*cl+rr*cr
                    if excess>=0:
                        continue
                    w=(u,a,b,1,L,1,R)
                    stats["negative-excess cases"]+=1
                    if word(g,w,s,k) is not None:
                        stats["original contains copy"]+=1
                        continue
                    cert=[]
                    for x,y in missing(g,w):
                        gg,ww,ids=split(g,w,x,y)
                        p=word(gg,ww,s,k)
                        if p is None:
                            stats["unsaturated"]+=1
                            if first is None:
                                first=(s,k,u,a,b,roles,ll,rr,m,excess,(x,y),len(cert))
                            break
                        cert.append(((x,y),p))
                    else:
                        return "COUNTEREXAMPLE",dict(stats),(s,k,u,a,b,roles,ll,rr,L,R,m,excess,cert)
    return "exhausted",dict(stats),first

print("one-component exact copy tests:",detailed(),flush=True)
```
