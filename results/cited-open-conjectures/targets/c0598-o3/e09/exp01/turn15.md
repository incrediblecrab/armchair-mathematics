```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import defaultdict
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

one=defaultdict(set)
two=[defaultdict(set),defaultdict(set)]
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
rank=[(i.bit_count(),min(d[i] for d in D)) for i in range(64)]
C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
B=C+(0,0)

def types(G,x):
    n=len(G)
    ok=bytearray(bool(t&63) and (t&192!=192 or rank[t&63]>=rank[x]) for t in range(1<<n))
    for S,e,free in proj(n,5):
        for pat in one[code(G,S)]:
            v=e[pat]
            for f in free: ok[v|f]=0
    return tuple(i for i,b in enumerate(ok) if b)

@lru_cache(None)
def places(n):
    P=list(cwr(range(n),3))
    return P,{p:i for i,p in enumerate(P)}

def mapset(s,tab):
    m=0
    for j in bits(s): m|=tab[j]
    return m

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
        self.A=[tuple({self.ix[tuple(sorted(q))] for q in product(*(M[i] for i in p))}) for p in P]
        self.L=[full&~(R[i]|R[j]|R[k]) for i,j,k in P]

    def prune(self,target,r):
        L=self.L
        while all(L) and L[target]>>r&1:
            reach={}
            for s in set(L):
                m=0
                for j in bits(s):
                    m|=self.R[j]
                    if m==self.full: break
                reach[s]=m
            reach=[reach[s] for s in L]
            N=[]
            for i,s in enumerate(L):
                for d in self.A[i]:
                    s&=reach[d]
                    if not s: break
                N.append(s)
            if L==N: return True
            L=self.L=N
        return False

def run(x,t,p,seconds):
    start=monotonic()
    G=add(add(B,x|192),t)
    n=len(G)
    old=(1<<n)-1
    V=types(G,x)
    g=Game(G,V)
    d=g.ix[p]
    idx={v:n+i for i,v in enumerate(V)}
    allow=g.full
    children={}
    def child(j):
        if j not in children:
            H=add(G,V[j-n])
            U=tuple(u for u in types(H,x) if allow>>idx[u&old]&1)
            q=Game(H,U)
            pre=[0]*(n+len(V))
            for a,b in enumerate(list(range(n))+[j]+[idx[u&old] for u in U]):
                pre[b]|=1<<a
            children[j]=(q,pre)
        return children[j]
    emb=[places(n+1)[1][z] for z in g.P]
    for sweep in range(6):
        if not g.prune(d,9):
            print("CLOSED",x,t,"sweep",sweep,"allowed outside",allow.bit_count()-n,
                  "time",round(monotonic()-start,2),flush=True)
            return
        base=g.L[:]
        banned=0
        own=base[:]
        for j in bits(allow&~old):
            if monotonic()-start>seconds:
                print("TIME",x,t,sweep,"banned so far",banned.bit_count(),flush=True)
                return
            q,pre=child(j)
            active=mapset(allow&~banned,pre)
            q.L=[s&active for s in q.L]
            seeds={s:mapset(s,pre) for s in set(base)}
            for i,e in enumerate(emb): q.L[e]&=seeds[base[i]]
            if not q.prune(emb[d],9):
                # Presence of this type anywhere would lose the required
                # anchored state, even if the robber never uses this type.
                banned|=1<<j
            else:
                for i,e in enumerate(emb):
                    if not q.L[e]>>n&1: own[i]&=~(1<<j)
        allow&=~banned
        g.L=[s&allow for s in own]
        print("anchor",x,t,"sweep",sweep+1,"forbidden types",banned.bit_count(),
              "allowed outside",allow.bit_count()-n,"states",sum(s.bit_count() for s in g.L),
              "seconds",round(monotonic()-start,2),flush=True)
        for j in bits(banned): children.pop(j,None)
        if not banned and g.L==base: break
    if not g.prune(d,9):
        print("CLOSED",x,t,flush=True)
    else:
        opens=sorted((s.bit_count(),z,tuple(V[j-n] for j in bits(s)))
                     for s,z in zip(g.L,g.P) if not s&old)
        print("residual",x,t,"best outside-only opening",opens[:1],flush=True)

# The omitted partners 228 and 146 are equivalent by a cycle reflection
# fixing the opening or by exchanging the two missed vertices, respectively.
for x,t,p in [(9,210,(0,3,8)),(21,82,(0,2,8)),(21,234,(0,2,8)),
              (9,246,(0,3,8)),(21,250,(0,2,8))]:
    run(x,t,p,48)
```
