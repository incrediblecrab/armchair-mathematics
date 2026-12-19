```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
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
    return sum((G[v]>>u&1)<<(j*(j-1)//2+i) for j,v in enumerate(S) for i,u in enumerate(S[:j]))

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
def proj(n,k):
    return [(S,scatter(S),scatter(tuple(i for i in range(n) if i not in S)) if k==5 else ())
            for S in cb(range(n),k)]

def types(G):
    n=len(G)
    ok=bytearray(bool(t&63) for t in range(1<<n))
    for S,e,free in proj(n,5):
        for pat in one[code(G,S)]:
            v=e[pat]
            for f in free: ok[v|f]=0
    return tuple(i for i,b in enumerate(ok) if b)

@lru_cache(None)
def places(n):
    P=list(cwr(range(n),3))
    return P,{p:i for i,p in enumerate(P)}

def solve(G,T):
    n=len(G)
    h=n+len(T)
    full=(1<<h)-1
    ext=full^((1<<n)-1)
    R=[g|(1<<i)|mask(n+j for j,t in enumerate(T) if t>>i&1) for i,g in enumerate(G)]
    R.extend(t|ext for t in T)
    for S,e,_ in proj(n,4):
        exc=two[code(G,S)]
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
    P,ix=places(n)
    M=[tuple(bits(g|(1<<i))) for i,g in enumerate(G)]
    A=[tuple({ix[tuple(sorted(q))] for q in product(*(M[i] for i in p))}) for p in P]
    L=[full&~(R[i]|R[j]|R[k]) for i,j,k in P]
    while all(L):
        reach={}
        for s in set(L):
            v=0
            for j in bits(s):
                v|=R[j]
                if v==full: break
            reach[s]=v
        reach=[reach[s] for s in L]
        U=[]
        for i,s in enumerate(L):
            for d in A[i]:
                s&=reach[d]
                if not s: break
            U.append(s)
        if L==U: return L
        L=U
    return None

def assess(G,T):
    L=solve(G,T)
    if L is None: return "direct",None
    n=len(G)
    old=(1<<n)-1
    U=set(T)
    cand=sorted((s.bit_count(),p,tuple(T[j-n] for j in bits(s)))
                for s,p in zip(L,places(n)[0]) if not s&old)
    cache={}
    for _,p,W in cand:
        for t in W:
            if t not in cache:
                H=add(G,t)
                cache[t]=solve(H,tuple(u for u in types(H) if u&old in U))
            V=cache[t]
            if V is not None and V[places(n+1)[1][p]]>>n&1: break
        else: return "one pin",p
    return "residual",cand[0] if cand else None

D=[scatter(tuple((h+e*i)%6 for i in range(6))) for h in range(6) for e in (-1,1)]
def rank(z,group):
    return z.bit_count(),min(d[z] for d in group)
C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
B=C+(0,0)
t0=monotonic()

# If either a or b lacks a private neighbor relative to the pair, its
# neighborhood is included in the other's. Delete the smaller one:
# shadow it by the other; once the shadow is caught, hold its captor
# still while a second cop approaches the immobilized real robber.
# First test the resulting one-missed-cycle subproblem.
A=C+(0,)
for x in sorted({min(d[t&63] for d in D) for t in types(A) if t&64}):
    G=add(A,x|64)
    T=tuple(t for t in types(G) if not t&64 or rank(t&63,D)>=rank(x,D))
    print("one missed, minimum trace",x,"types",len(T),assess(G,T),flush=True)

# Otherwise take a minimum private neighbor on each side, retaining the
# common witness. Only the residual private-root classes of turn 11 remain.
for x,w in ((9,73),(9,329),(9,338),(21,73),(21,329)):
    G=add(add(B,x|192),w)
    stab=[d for d in D if d[x]==x]
    fix=[d for d in stab if d[w&63]==w&63]
    def pr(t): return rank(t&63,stab)+(t>>8&1,)
    def second(t): return rank(t&63,fix)+(t>>8&3,)
    def eligible(t):
        f=t&192
        return ((f!=192 or rank(t&63,D)>=rank(x,D)) and
                (f not in (64,128) or pr(t)>=pr(w)))
    T=tuple(t for t in types(G) if eligible(t))
    choices=[t for t in T if t&192==128 and second(t)[1]==(t&63)]
    stats=Counter()
    residual=[]
    for z in choices:
        H=add(G,z)
        U=tuple(t for t in types(H) if eligible(t) and (t&192!=128 or second(t)>=second(z)))
        state,data=assess(H,U)
        stats[state]+=1
        if state=="residual": residual.append((z,len(U),data))
    print("common and both private",x,w,"cases",len(choices),"results",dict(stats),
          "remaining",residual,flush=True)
print("seconds",round(monotonic()-t0,2))
```
