```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def mask(it):
    return sum(1<<j for j in it)

def add(G,t):
    return tuple(g|((t>>i&1)<<len(G)) for i,g in enumerate(G))+(t,)

def code(G,S):
    return sum(((G[v]>>u)&1)<<(j*(j-1)//2+i)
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

@lru_cache(None)
def projections(n,k):
    return tuple((S,scatter(S),scatter(tuple(i for i in range(n) if i not in S)))
                 for S in cb(range(n),k))

def types(G):
    n=len(G)
    ok=bytearray(bool(t&63) for t in range(1<<n))
    for S,e,free in projections(n,5):
        for v in one[code(G,S)]:
            v=e[v]
            for f in free: ok[v|f]=0
    return tuple(i for i,x in enumerate(ok) if x)

@lru_cache(None)
def places(n):
    P=list(cwr(range(n),3))
    return P,{p:i for i,p in enumerate(P)}

def solve(G,T):
    n=len(G)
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
                for j in groups[u]: R[j]&=~gm[v]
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
        if nxt==live: return live
        live=nxt
    return None

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
B=C+(0,0)
D=[scatter(tuple((h+e*i)%6 for i in range(6))) for h in range(6) for e in (-1,1)]

@lru_cache(None)
def pair(x,y):
    return min(tuple(sorted((d[x],d[y]))) for d in D)

@lru_cache(None)
def single(x):
    return min(d[x] for d in D)

def roots():
    for x in sorted({single(t&63) for t in types(B) if t&192==192}):
        yield (x,),add(B,x|192)
    for x in sorted({single(t&63) for t in types(B) if t&192==64}):
        G=add(B,x|64)
        for t in types(G):
            y=t&63
            if t&192==128 and pair(x,y)==(x,y):
                yield (x,y,t>>8),add(G,t)

# Choose among all available witnesses and all cycle relabelings. Favor
# a smaller total number of cycle incidences, then the canonical masks.
def rank(k):
    return sum(t.bit_count() for t in (k[:2] if len(k)==3 else k)),k

def eligible(k,t):
    z=t&63
    f=t&192
    if len(k)==1:
        return f!=192 or rank((single(z),))>=rank(k)
    x,y,e=k
    if f==192: return False
    if f==64: return rank(pair(z,y)+(t>>9&1,))>=rank(k)
    if f==128: return rank(pair(x,z)+(t>>8&1,))>=rank(k)
    return True

start=monotonic()
stats=Counter()
hard=[]
for k,G in roots():
    n=len(G)
    T=tuple(t for t in types(G) if eligible(k,t))
    L=solve(G,T)
    if L is None:
        stats["direct game"]+=1
        continue
    P,ix=places(n)
    # Pin a possible initial robber, retaining all original witnesses.
    # A globally winning opening on that extension also excludes it.
    pin={}
    def possible(p,j):
        if j<n: return True
        t=T[j-n]
        if t not in pin:
            H=add(G,t)
            U=tuple(z for z in types(H) if eligible(k,z))
            pin[t]=solve(H,U)
        live=pin[t]
        return live is not None and bool(live[places(n+1)[1][p]]&(1<<n))
    pinned=(1<<n)-1
    order=sorted(range(len(P)),key=lambda i:((L[i]&pinned).bit_count(),L[i].bit_count(),P[i]))
    best=None
    for i in order:
        if L[i]&pinned: break
        if any(possible(P[i],j) for j in bits(L[i])): continue
        best=P[i]
        break
    if best is not None:
        stats["pin initial robber"]+=1
    else:
        stats["unresolved"]+=1
        i=order[0]
        hard.append((k,len(T),P[i],tuple(bits(L[i]&pinned)),L[i].bit_count(),len(pin)))
    if monotonic()-start>235:
        print("time limit reached after",sum(stats.values()),"roots",flush=True)
        break
print("minimum-trace census, no connected-domination shortcut",dict(stats))
print("unresolved: key, type count, best opening, live pinned vertices, total live at opening, pins tried")
for row in hard: print(row)
print("seconds",round(monotonic()-start,2))
```
