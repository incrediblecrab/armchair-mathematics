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
    return [(S,scatter(S),scatter(tuple(i for i in range(n) if i not in S)) if k==5 else ())
            for S in cb(range(n),k)]

D=[scatter(tuple((h+e*i)%6 for i in range(6))) for h in range(6) for e in (-1,1)]
ranks=[(i.bit_count(),min(d[i] for d in D)) for i in range(64)]
C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
B=C+(0,0)

def types(G,x):
    n=len(G)
    ok=bytearray(bool(t&63) and (t&192!=192 or ranks[t&63]>=ranks[x]) for t in range(1<<n))
    for S,e,free in projections(n,5):
        for pat in one[code(G,S)]:
            v=e[pat]
            for f in free: ok[v|f]=0
    return tuple(i for i,b in enumerate(ok) if b)

@lru_cache(None)
def places(n):
    P=list(cwr(range(n),3))
    return P,{p:i for i,p in enumerate(P)}

class Game:
    def __init__(self,G,x):
        self.G,self.x=G,x
        n=self.n=len(G)
        T=self.T=types(G,x)
        self.ids={t:n+j for j,t in enumerate(T)}
        h=n+len(T)
        full=self.full=(1<<h)-1
        ext=full^((1<<n)-1)
        R=[g|(1<<i)|mask(n+j for j,t in enumerate(T) if t>>i&1) for i,g in enumerate(G)]
        R.extend(t|ext for t in T)
        for S,e,_ in projections(n,4):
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
        self.R=R
        P,self.ix=places(n)
        self.P=P
        M=[tuple(bits(g|(1<<i))) for i,g in enumerate(G)]
        self.A=[tuple(sorted({self.ix[tuple(sorted(q))] for q in product(*(M[i] for i in p))}))
                for p in P]
        self.L=[full&~(R[i]|R[j]|R[k]) for i,j,k in P]

    def prune(self):
        L=self.L
        while all(L):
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
            if L==N: break
            L=N
        self.L=L
        return all(L)

class Lift:
    def __init__(self,par,t):
        self.game=g=Game(add(par.G,t),par.x)
        self.emb=[g.ix[p] for p in par.P]
        n=par.n
        self.bit=1<<par.ids[t]
        low=(1<<n)-1
        image=list(range(n))+[par.ids[t]]+[par.ids[u&low] for u in g.T]
        pre=[0]*(n+len(par.T))
        for i,j in enumerate(image): pre[j]|=1<<i
        self.pre=pre
        self.since=par.L[:]
        self.dead=False
        self.seed(par,True)

    def seed(self,par,first=False):
        if self.dead: return
        g=self.game
        for i,j in enumerate(self.emb):
            lost=(par.full if first else self.since[i]) & ~par.L[i]
            q=0
            for v in bits(lost): q|=self.pre[v]
            g.L[j]&=~q
        self.since=par.L[:]
        self.dead=not g.prune()

    def pull(self,par):
        b=1<<par.n
        changes=0
        for i,j in enumerate(self.emb):
            if par.L[i]&self.bit and (self.dead or not self.game.L[j]&b):
                par.L[i]^=self.bit
                changes+=1
        return changes

def experiment(x,limit):
    t0=monotonic()
    par=Game(add(B,x|192),x)
    par.prune()
    n=par.n
    old=(1<<n)-1
    lifts={}
    def info():
        i=min(range(len(par.P)),key=lambda i:((par.L[i]&old).bit_count(),par.L[i].bit_count(),par.P[i]))
        return par.P[i],tuple(j if j<n else ("t",par.T[j-n]) for j in bits(par.L[i]))
    print("root",x,"unrefined",sum(s.bit_count() for s in par.L),info(),flush=True)
    for it in range(5):
        used=Counter(j for s in par.L for j in bits(s&~old))
        freq=Counter()
        for s in par.L:
            if not s&old and s.bit_count()<=15:
                for j in bits(s): freq[j]+=16-s.bit_count()
        order=sorted(used,key=lambda j:(-freq[j],used[j],j))
        changes=0
        for num,j in enumerate(order):
            if monotonic()-t0>limit:
                print("time limit",x,it,num,info(),flush=True)
                return
            t=par.T[j-n]
            if t not in lifts:
                lifts[t]=Lift(par,t)
            else:
                lifts[t].seed(par)
            delta=lifts[t].pull(par)
            changes+=delta
            if delta and not par.prune():
                print("empty opening",x,par.P[par.L.index(0)],"after sweep",it+1,
                      "pins processed this sweep",num+1,"distinct pins",len(lifts),
                      "remaining states",sum(s.bit_count() for s in par.L),
                      "seconds",round(monotonic()-t0,2),flush=True)
                return
        print("sweep",x,it+1,"explicit deletions",changes,"remaining",
              sum(s.bit_count() for s in par.L),"best opening",info(),flush=True)
        if not changes: break

for x in (9,21):
    experiment(x,110)
```
