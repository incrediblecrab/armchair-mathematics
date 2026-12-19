```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic

def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m^=v

def mask(xs):
    return sum(1<<i for i in xs)

def add(G,t):
    return tuple(g|((t>>i&1)<<len(G)) for i,g in enumerate(G))+(t,)

def code(G,S):
    return sum((G[v]>>u&1)<<(j*(j-1)//2+i)
               for j,v in enumerate(S) for i,u in enumerate(S[:j]))

one,two=defaultdict(set),defaultdict(set)
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E=[0]*6
    for i,j in zip(p,p[1:]):
        E[i]|=1<<j
        E[j]|=1<<i
    g=code(E,range(6))
    one[g&1023].add(g>>10)
    if g>>14: two[g&63].add(((g>>6)&15,(g>>10)&15))

@lru_cache(None)
def scatter(S):
    return tuple(mask(S[i] for i in bits(m)) for m in range(1<<len(S)))

D=[scatter(tuple((h+e*i)%6 for i in range(6))) for h in range(6) for e in (-1,1)]
ranks=[(i.bit_count(),min(d[i] for d in D)) for i in range(64)]
C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
B=C+(0,0)

@lru_cache(None)
def projections(n,k):
    return [(S,scatter(S),scatter(tuple(i for i in range(n) if i not in S)) if k==5 else ())
            for S in cb(range(n),k)]

def types(G,x):
    n=len(G)
    ok=bytearray(bool(t&63) and (t&192!=192 or ranks[t&63]>=ranks[x]) for t in range(1<<n))
    for S,e,free in projections(n,5):
        for v in one[code(G,S)]:
            v=e[v]
            for f in free: ok[v|f]=0
    return tuple(i for i,b in enumerate(ok) if b)

@lru_cache(None)
def places(n):
    P=list(cwr(range(n),3))
    return P,{p:i for i,p in enumerate(P)}

@lru_cache(maxsize=180)
def model(G,x):
    n=len(G)
    T=types(G,x)
    h=n+len(T)
    allr=(1<<h)-1
    ext=allr^((1<<n)-1)
    R=[g|(1<<i)|mask(n+j for j,t in enumerate(T) if t>>i&1) for i,g in enumerate(G)]
    R.extend(t|ext for t in T)
    for S,e,_ in projections(n,4):
        exc=two[code(G,S)]
        if not exc: continue
        ix={v:i for i,v in enumerate(e)}
        groups=[[] for _ in e]
        for j,t in enumerate(T): groups[ix[t&e[-1]]].append(n+j)
        gm=[mask(row) for row in groups]
        for u,v in exc:
            if gm[v]:
                avoid=~gm[v]
                for j in groups[u]: R[j]&=avoid
    for j in range(n,h): R[j]|=1<<j
    P,ix=places(n)
    M=[tuple(bits(g|(1<<i))) for i,g in enumerate(G)]
    A=[tuple(sorted({ix[tuple(sorted(q))] for q in product(*(M[i] for i in p))})) for p in P]
    live=[allr&~(R[i]|R[j]|R[k]) for i,j,k in P]
    while all(live):
        reach={}
        for s in set(live):
            m=0
            for j in bits(s):
                m|=R[j]
                if m==allr: break
            reach[s]=m
        reach=[reach[s] for s in live]
        nxt=[]
        for i,s in enumerate(live):
            for d in A[i]:
                s&=reach[d]
                if not s: break
            nxt.append(s)
        if nxt==live: return T,R,A,live
        live=nxt
    return T,R,A,None

def test(G,x,anchors):
    T,R,A,L=model(G,x)
    ix=places(len(G))[1]
    return L is None or any(not L[ix[p]]>>v&1 for p,v in anchors)

def options(G,x,anchors,cap):
    n=len(G)
    old=(1<<n)-1
    T,R,A,L=model(G,x)
    P,ix=places(n)
    opts={}
    def submit(m,d):
        if not m or m&old or m.bit_count()>cap: return
        W=tuple(T[j-n] for j in bits(m))
        opts[W,d]=1
    for d,s in enumerate(L): submit(s,d)
    for p,r in anchors:
        for d in A[ix[p]]: submit(R[r]&L[d],d)
    return sorted(((W,P[d]) for W,d in opts),key=lambda z:(len(z[0]),z[1],z[0]))

def explore(G,x,anchors,depth,deadline,stats):
    stats["calls"]+=1
    if monotonic()>deadline: return False
    if test(G,x,anchors):
        stats["terminal"]+=1
        return True
    if depth==0: return False
    opts=options(G,x,anchors,24)
    if not opts: return False
    # Compare cuts by number of viable children before descending. Anchors
    # express necessary survival, never an assumption that all copies evade.
    best=[]
    for W,p in opts[:18]:
        fail=[]
        for t in W:
            if monotonic()>deadline: return False
            H=add(G,t)
            anchors2=anchors+((p,len(G)),)
            if not test(H,x,anchors2): fail.append(t)
        if not fail:
            stats["one-pin certificate"]+=1
            if len(G)<=10: print("closed",x,"order",len(G),"anchors",anchors,"challenge",p,"W",W,flush=True)
            return True
        best.append((len(fail),len(W),p,tuple(fail),W))
    if depth==1: return False
    for _,__,p,fail,W in sorted(best)[:3]:
        if all(explore(add(G,t),x,anchors+((p,len(G)),),depth-1,deadline,stats) for t in fail):
            stats["branch certificate"]+=1
            if len(G)<=10: print("closed branch",x,"order",len(G),"anchors",anchors,"challenge",p,
                                  "W",W,"deeper",fail,flush=True)
            return True
    return False

for x in (11,15,23,21,9,63):
    t0=monotonic()
    stats=Counter()
    G=add(B,x|192)
    ans=explore(G,x,(),3,t0+38,stats)
    print("common root",x,"closed",ans,"work",dict(stats),"seconds",round(monotonic()-t0,2),flush=True)
    model.cache_clear()
```
