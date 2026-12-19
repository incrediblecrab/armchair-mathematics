```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Recheck the five four-star roots left by turn 9. Propagate singleton
# NAMED replies as winning states, not just the replies that add a vertex.
# A winning star centered at any equivalent vacancy must be one of the
# unclosed turn-9 patterns; this also restricts an unnamed fourth winner.
E=tuple(combinations(range(4),2)); Q=tuple(range(4))
live={7:{31},31:{31,63},63:{31,63}}
def bits(x):
    while x:
        a=x&-x;yield a.bit_length()-1;x-=a
def rel(f,p):
    return sum(((f>>E.index(tuple(sorted((p[i],p[j])))))&1)<<k for k,(i,j) in enumerate(E))
def startgraph(b,f):
    A=tuple(sum(1<<j for j in Q if i!=j and b>>E.index(tuple(sorted((i,j))))&1) for i in Q)
    for j in Q:A=add(A,(1<<j)|sum(1<<(4+t) for t in range(j) if f>>E.index((t,j))&1))
    return A
def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)
def catalog(q):
    B={}
    for p in permutations(range(6)):
        if q==4 and abs(p[4]-p[5])!=1:continue
        k=sum(1<<t for t,(i,j) in enumerate(combinations(range(q),2)) if abs(p[i]-p[j])==1)
        v=tuple(sum(1<<i for i in range(q) if abs(p[i]-p[j])==1) for j in range(q,6))
        B.setdefault(k,set()).add(v)
    return B
cat={q:catalog(q) for q in (4,5)}
@lru_cache(None)
def subs(n,q):
    return [(I,tuple(combinations(I,2))) for I in combinations(range(n),q)]
def patterns(A,q):
    for I,es in subs(len(A),q):
        k=sum(((A[i]>>j)&1)<<t for t,(i,j) in enumerate(es))
        if k in cat[q]:yield I,cat[q][k]
@lru_cache(None)
def coord(n,j):
    h=1<<j
    return (((1<<(1<<n))-1)//((1<<h)+1))<<h
@lru_cache(maxsize=9000)
def cube(n,I,m):
    a=(1<<(1<<n))-1
    for t,i in enumerate(I):a &= coord(n,i) if m>>t&1 else ~coord(n,i)
    return a
def model(A,req,allowed):
    n=len(A);named=(1<<n)-1
    ok=((1<<(1<<n))-1)&~cube(n,Q,0)
    for I,B in patterns(A,5):
        for m, in B:ok&=~cube(n,I,m)
    xs=list(bits(ok))
    # Dense index for the game; incidence-pattern catalogues retain their
    # natural sparse bit indices for intersections.
    cv={m:1<<(k+n) for k,m in enumerate(xs)}
    def pack(S):return sum(cv[m] for m in bits(S))
    adj={m:ok for m in xs}
    for I,B in patterns(A,4):
        groups={}
        for x,y in B:groups[x]=groups.get(x,0)|cube(n,I,y)
        for x,bad in groups.items():
            if bad&ok:
                for m in bits(cube(n,I,x)&ok):adj[m]&=~bad
    nb=[a|(1<<i)|pack(ok&coord(n,i)) for i,a in enumerate(A)]
    nb.extend(m|cv[m]|pack(adj[m]) for m in xs)
    full=(1<<len(nb))-1
    cs=list(combinations_with_replacement(range(n),3));ix={c:k for k,c in enumerate(cs)}
    lists=[tuple(bits(a|(1<<i))) for i,a in enumerate(A)]
    mv=[tuple({ix[tuple(sorted(t))] for t in product(*(lists[i] for i in c))}) for c in cs]
    T=[full&~(nb[i]|nb[j]|nb[k]) for i,j,k in cs]
    vac=[ix[tuple(k for k in Q if k!=j)] for j in Q]
    fixed=[0]*len(cs)
    for c,r in req:fixed[ix[c]]|=1<<r
    def saturate():
        changed=True
        while changed:
            changed=False
            for d,s in enumerate(T):
                if not s or fixed[d]&~s:return False
                if s<=named and not s&(s-1) and not fixed[d]&s:
                    fixed[d]|=s;changed=True
            for k,rs in enumerate(fixed):
                for r in bits(rs):
                    for d in mv[k]:
                        opts=nb[r]&T[d]
                        if not opts:return False
                        if opts<=named and not opts&(opts-1) and not fixed[d]&opts:
                            fixed[d]|=opts;changed=True
        return True
    def crossfilter():
        # Try one candidate winner together with three already mandatory
        # named winners. All six edges are determined in this test.
        old=tuple(T[k] for k in vac)
        for j in Q:
            other=[h for h in Q if h!=j]
            for tup in product(*(bits(fixed[vac[h]]) for h in other)):
                ind=dict(zip(other,tup));k0=0
                for t,(h,l) in enumerate(E):
                    if h!=j and l!=j and A[ind[h]]>>ind[l]&1:k0|=1<<t
                for mask in range(8):
                    f=k0
                    for t,h in enumerate(other):
                        if mask>>t&1:f|=1<<E.index(tuple(sorted((j,h))))
                    if f in allowed:continue
                    victims=T[vac[j]]
                    for t,r in enumerate(tup):
                        victims&=nb[r] if mask>>t&1 else ~nb[r]
                    T[vac[j]]&=~victims
        return old!=tuple(T[k] for k in vac)
    while True:
        if not saturate():return False,"required/opening"
        cut=crossfilter()
        if any(not s or fixed[k]&~s for k,s in enumerate(T)):return False,"quartet"
        cache={};U=[]
        for s in set(T):
            z=0
            for r in bits(s):z|=nb[r]
            cache[s]=z
        reach=[cache[s] for s in T]
        for s,ds in zip(T,mv):
            for d in ds:
                s&=reach[d]
                if not s:break
            U.append(s)
        if U==T and not cut:break
        T=U
    # Branch on named disjunctions as well. For any chosen obligation at
    # least one option must win; it is sound to reuse already forced states.
    opts={}
    def offer(d,s):
        if not fixed[d]&s:opts[d,s]=None
    for d,s in enumerate(T):offer(d,s)
    for k,rs in enumerate(fixed):
        for r in bits(rs):
            for d in mv[k]:offer(d,T[d]&nb[r])
    if not opts:return None,"named evasion"
    d,s=min(opts,key=lambda z:(z[1].bit_count()+((z[1]&~named).bit_count())*.7,
                                (z[1]&~named).bit_count(),z))
    keep=tuple((cs[k],r) for k,rs in enumerate(fixed) for r in bits(rs))
    return (keep,cs[d],[(r,None) if r<n else (n,xs[r-n]) for r in bits(s)]),None

beg=time.monotonic()
for b in (7,31,63):
    i=1 if b==7 else 0
    aut=[p for p in permutations(Q) if rel(b,p)==b]
    # An unrooted four-winner edge pattern is permitted unless it
    # contains a distinguished winning star previously eliminated.
    def permitted(fs):
        return {f for f in range(64) if all(
            not all((g>>E.index(tuple(sorted((i,j)))))&1 for j in Q if j!=i)
            or min(rel(g,p) for p in aut if p[i]==i) in fs
            for g in (rel(f,p) for p in aut))}
    pool=set(live[b])
    for f in sorted(live[b]):
        A=startgraph(b,f)
        req=tuple((tuple(k for k in Q if k!=j),4+j) for j in Q)
        F=permitted(pool)
        stats=Counter();end=min(beg+250,time.monotonic()+47)
        def dfs(A,req,depth):
            n=len(A)
            if n>15 or depth>35 or time.monotonic()>end:return ("cutoff",n,depth)
            stats[n]+=1
            br,why=model(A,req,F)
            if br is False:
                stats[why]+=1
                return None
            if br is None:return (why,n,req)
            R,c,ops=br
            for r,m in ops:
                z=dfs(add(A,m) if m is not None else A,R+((c,r),),depth+1)
                if z is not None:return ((c,r,m,len(ops)),z)
            return None
        trace=dfs(A,req,0)
        if trace is None:pool.remove(f)
        print("Q",b,"root",f,"closed",trace is None,"stats",dict(stats),
              "first unresolved trace",trace,flush=True)
    print("remaining four-star masks",b,sorted(pool),flush=True)
```
