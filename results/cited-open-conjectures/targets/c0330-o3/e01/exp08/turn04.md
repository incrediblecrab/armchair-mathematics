```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
from collections import defaultdict, Counter
from math import comb
import numpy as np

# Exhaust disconnected unions of independent-bag paths AND cycles at k=4.
# Zero-weight sites split components; arbitrary isolates only shift h and s.
# Write alpha=alpha(F), T=tau(F)=n-alpha, c=alpha-s, so m=T+c.
# Since alpha <= h <= alpha+2 and s=h-3, c is 1, 2, or 3.
# The repaired clique gives s independent vertices outside N[u] union N[v].
# They can be augmented by the entire bag of u, so every bag weighs <=c.
# For a component with cover number t, its share of those s vertices must
# be >=alpha(component)-c. Thus its maximum degree is <=t+c-1, and its
# edge count is <=t*min(2c,t+c-1). These bounds hold also after padding.
def f(m):
    return comb(m,2)-(m+3*(m%2))//2

def partitions(T,lo=1):
    if not T:
        yield ()
    for i in range(lo,T+1):
        for rest in partitions(T-i,i):
            yield (i,)+rest

def upper(c,t):
    return t*min(2*c,t+c-1)

def words(b,c,cycle):
    for w in product(range(1,c+1),repeat=b):
        if w>w[::-1]:
            continue
        if cycle and any(w>v[i:]+v[:i] for v in (w,w[::-1]) for i in range(b)):
            continue
        yield w

def edges(b,cycle):
    return [(i,i+1) for i in range(b-1)]+([(b-1,0)] if cycle else [])

def components(c,need):
    by=defaultdict(list)
    top=max(need)
    for b in range(2,2*top+2):
        for cyc in (False,True):
            if cyc and b<3:
                continue
            # Matching on the occupied sites has size floor(b/2).
            if all(t<b//2 for t in need):
                continue
            E=edges(b,cyc)
            nb=[0]*b
            for i,j in E:
                nb[i]|=1<<j
                nb[j]|=1<<i
            W=np.array(list(words(b,c,cyc)),dtype=np.int16)
            full=(1<<b)-1
            @lru_cache(None)
            def alpha(mask):
                if not mask:
                    return np.zeros(len(W),dtype=np.int16)
                x=mask&-mask
                i=x.bit_length()-1
                return np.maximum(alpha(mask^x),W[:,i]+alpha(mask&~(nb[i]|x)))
            a=alpha(full)
            t=W.sum(axis=1)-a
            ec=sum(W[:,i]*W[:,j] for i,j in E)
            good=np.ones(len(W),dtype=bool)
            for i,j in E:
                outside=full&~(nb[i]|nb[j]|(1<<i)|(1<<j))
                good &= a-alpha(outside)<=c
            for tau,minimum in need.items():
                for j in np.flatnonzero(good&(t==tau)&(ec>=minimum)):
                    by[tau].append((int(ec[j]),cyc,tuple(map(int,W[j]))))
            alpha.cache_clear()
    return by

# Normalize the three exact retained maxima by the original component alpha:
# (independent, at most one edge, nonisolated part contained in P4).
# A union uses at most one P4 component or one edge from each of two parts.
def merge(p,q):
    a,b,h=p
    A,B,H=q
    return (a+A,max(a+B,b+A),max(h+A,a+H,b+B))

@lru_cache(None)
def component_profile(rec):
    ec,cyc,w=rec
    bag=[i for i,x in enumerate(w) for _ in range(x)]
    n=len(bag)
    E=edges(len(w),cyc)
    links={frozenset(e) for e in E}
    N=[0]*n
    for i,j in combinations(range(n),2):
        if frozenset((bag[i],bag[j])) in links:
            N[i]|=1<<j
            N[j]|=1<<i
    def best():
        @lru_cache(None)
        def alpha(mask):
            if not mask:
                return 0
            x=mask&-mask
            i=x.bit_length()-1
            return max(alpha(mask^x),1+alpha(mask&~(x|N[i])))
        full=(1<<n)-1
        a=b=h=alpha(full)
        for k in (2,3,4):
            for S in combinations(range(n),k):
                mask=sum(1<<i for i in S)
                ds=[(mask&N[i]).bit_count() for i in S]
                if min(ds)==0 or max(ds)>2 or sum(ds)>6 or (k,sum(ds))==(3,6):
                    continue
                rem=full^mask
                for i in S:
                    rem &= ~N[i]
                val=k+alpha(rem)
                h=max(h,val)
                if k==2:
                    b=max(b,val)
        return a,b,h
    p=best()
    after=set()
    for i,j in E:
        u,v=bag.index(i),bag.index(j)
        N[u]^=1<<v
        N[v]^=1<<u
        after.add(tuple(x-p[0] for x in best()))
        N[u]^=1<<v
        N[v]^=1<<u
    return tuple(x-p[0] for x in p),tuple(sorted(after))

def run():
    # m>=14 impossible because e<=6T<=6(m-1) and f(m)>=6(m-1)
    # there and thereafter. For each partition of T, first sum the local
    # edge bounds to avoid enumerating components which cannot participate.
    for c in (1,2,3):
        part=[]
        need={}
        for m in range(4,14):
            T=m-c
            for ts in partitions(T):
                if len(ts)<2:
                    continue
                tot=sum(upper(c,t) for t in ts)
                if tot<=f(m):
                    continue
                part.append((ts,m))
                for t in ts:
                    req=f(m)+1-(tot-upper(c,t))
                    need[t]=min(need.get(t,10**9),req)
        print("c",c,"partitions passing initial bound",part,flush=True)
        pool=components(c,need) if need else {}
        print("c",c,"eligible local components by tau (count, max edges)",
              {t:(len(pool[t]),max((r[0] for r in pool[t]),default=None))
               for t in need},flush=True)
        st=Counter()
        for ts,m in part:
            if any(not pool[t] for t in ts):
                continue
            mx=[max(r[0] for r in pool[t]) for t in ts]
            if sum(mx)<=f(m):
                continue
            # Only calculate deletion profiles for genuinely dense unions.
            opts=[sorted([r for r in pool[t] if r[0]+sum(mx)-v>f(m)])
                  for t,v in zip(ts,mx)]
            for R in product(*opts):
                if any(ts[i]==ts[i-1] and R[i]<R[i-1] for i in range(1,len(ts))):
                    continue
                ec=sum(r[0] for r in R)
                if ec<=f(m):
                    continue
                st['dense, clique-compatible at proposed c']+=1
                Q=[component_profile(r) for r in R]
                pre=[(0,0,0)]
                for p,_ in Q:
                    pre.append(merge(pre[-1],p))
                if pre[-1][2]!=3-c:
                    continue
                st['also correct h']+=1
                suffix=(0,0,0)
                for i in reversed(range(len(R))):
                    others=merge(pre[i],suffix)
                    if any(merge(others,p)[2]!=4-c for p in Q[i][1]):
                        break
                    suffix=merge(suffix,Q[i][0])
                else:
                    n=sum(sum(r[2]) for r in R)
                    s=n-m
                    pad=max(0,4-s)
                    print("COUNTEREXAMPLE components (edges,cycle,weights)",R,
                          "extra F isolates",pad,"n,s,m,h,edges(F),gap",
                          (n+pad,s+pad,m,s+pad+3,ec,ec-f(m)),flush=True)
                    return
        print("c",c,"postfilters",dict(st),"strict saturated winners 0",flush=True)
run()
```
