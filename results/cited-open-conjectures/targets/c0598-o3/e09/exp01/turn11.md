```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m^=v

def mask(it):
    return sum(1<<j for j in it)

def add(G,t):
    return tuple(g|((t>>i&1)<<len(G)) for i,g in enumerate(G))+(t,)

def code(G,S):
    return sum((G[v]>>u&1)<<(j*(j-1)//2+i)
               for j,v in enumerate(S) for i,u in enumerate(S[:j]))

one,two=defaultdict(set),[defaultdict(set),defaultdict(set)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E=[0]*6
    for i,j in zip(p,p[1:]):
        E[i]|=1<<j
        E[j]|=1<<i
    g=code(E,range(6))
    one[g&1023].add(g>>10)
    two[g>>14][g&63].add(((g>>6)&15,(g>>10)&15))

@lru_cache(None)
def scatter(S):
    return tuple(mask(S[i] for i in bits(m)) for m in range(1<<len(S)))

@lru_cache(None)
def proj(n,k):
    return [(S,scatter(S),scatter(tuple(i for i in range(n) if i not in S)) if k==5 else ())
            for S in cb(range(n),k)]

D=[scatter(tuple((h+e*i)%6 for i in range(6))) for h in range(6) for e in (-1,1)]
ranks=[(i.bit_count(),min(d[i] for d in D)) for i in range(64)]
C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
B=C+(0,0)

def types(G,x):
    n=len(G)
    ok=bytearray(bool(t&63) and (t&192!=192 or ranks[t&63]>=ranks[x]) for t in range(1<<n))
    for S,e,free in proj(n,5):
        for pat in one[code(G,S)]:
            v=e[pat]
            for f in free: ok[v|f]=0
    return tuple(i for i,b in enumerate(ok) if b)

@lru_cache(None)
def places(n):
    P=list(cwr(range(n),3))
    return P,{p:i for i,p in enumerate(P)}

class Game:
    def __init__(self,G,T):
        n=self.n=len(G)
        self.G,self.T=G,T
        h=n+len(T)
        full=self.full=(1<<h)-1
        ext=full^((1<<n)-1)
        R=[g|(1<<i)|mask(n+j for j,t in enumerate(T) if t>>i&1) for i,g in enumerate(G)]
        R.extend(t|ext for t in T)
        for S,e,_ in proj(n,4):
            exc=two[1][code(G,S)]
            if not exc: continue
            idx={v:i for i,v in enumerate(e)}
            groups=[[] for _ in e]
            for j,t in enumerate(T): groups[idx[t&e[-1]]].append(n+j)
            gm=[mask(row) for row in groups]
            for u,v in exc:
                if gm[v]:
                    keep=~gm[v]
                    for j in groups[u]: R[j]&=keep
        for j in range(n,h): R[j]|=1<<j
        self.R=R
        P,self.ix=places(n)
        self.P=P
        M=[tuple(bits(g|(1<<i))) for i,g in enumerate(G)]
        A=[tuple(sorted({self.ix[tuple(sorted(q))] for q in product(*(M[i] for i in p))}))
           for p in P]
        L=[full&~(R[i]|R[j]|R[k]) for i,j,k in P]
        while all(L):
            reach={}
            for s in set(L):
                m=0
                for j in bits(s):
                    m|=R[j]
                    if m==full: break
                reach[s]=m
            reach=[reach[s] for s in L]
            N=[]
            for i,s in enumerate(L):
                for d in A[i]:
                    s&=reach[d]
                    if not s: break
                N.append(s)
            if L==N: break
            L=N
        self.L=L
        self.win=not all(L)

def experiment(x):
    G=add(B,x|192)
    T=types(G,x)
    stab=[d for d in D if d[x]==x]
    def pr(t):
        return ((t&63).bit_count(),min(d[t&63] for d in stab),t>>8&1)
    # Choose the least private neighbor of either missed vertex, if one
    # exists. Swapping the two missed vertices places its bit at 6.
    opts=[None]+[t for t in T if t&192==64 and pr(t)[1]==(t&63)]
    stats=Counter()
    residual=[]
    for w in opts:
        H=G if w is None else add(G,w)
        U=tuple(t for t in types(H,x)
                if t&192 in (0,192) or (w is not None and pr(t)>=pr(w)))
        g=Game(H,U)
        if g.win:
            stats["direct"]+=1
            continue
        n=len(H)
        old=(1<<n)-1
        low=(1<<n)-1
        opens=sorted(((s.bit_count(),p,tuple(U[j-n] for j in bits(s)))
                      for s,p in zip(g.L,g.P) if not s&old))
        cache={}
        def viable(t,p):
            if t not in cache:
                J=add(H,t)
                allowed=set(U)
                V=tuple(v for v in types(J,x) if v&low in allowed)
                q=Game(J,V)
                cache[t]=None if q.win else q.L
            L=cache[t]
            return L is not None and bool(L[places(n+1)[1][p]]&(1<<n))
        for _,p,W in opens:
            if all(not viable(t,p) for t in W):
                stats["pin robber"]+=1
                break
        else:
            stats["remains"]+=1
            residual.append((w,len(U),opens[0] if opens else None))
    print("minimum common trace",x,"minimum private cases",len(opts),
          "results",dict(stats),"residuals",residual,flush=True)

t0=monotonic()
for x in (9,21): experiment(x)
print("seconds",round(monotonic()-t0,2))
```
