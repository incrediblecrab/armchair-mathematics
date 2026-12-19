```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(it):
    return sum(1 << i for i in it)

def add(G,t):
    return tuple(g | ((t>>i&1)<<len(G)) for i,g in enumerate(G))+(t,)

def code(G,S):
    return sum((G[v]>>u&1) << (j*(j-1)//2+i)
               for j,v in enumerate(S) for i,u in enumerate(S[:j]))

one,two = defaultdict(set),defaultdict(set)
for p in permutations(range(6)):
    if p[0] > p[-1]: continue
    E=[0]*6
    for i,j in zip(p,p[1:]):
        E[i] |= 1<<j
        E[j] |= 1<<i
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
        self.A=[frozenset(self.ix[tuple(sorted(q))] for q in product(*(M[i] for i in p)))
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

def translate(s,table):
    z=0
    for j in bits(s): z|=table[j]
    return z

def refine(g,limit,depth,stats):
    if not g.prune(): return True
    n=g.n
    old=(1<<n)-1
    N=len(g.P)
    for sweep in range(5):
        if monotonic()>limit: return False
        # Each chosen opening must have a surviving robber somewhere on the
        # SAME graph. If it is a legal next placement, the reply must also
        # be in the closed neighborhood of the current robber.
        ds=sorted(range(N),key=lambda d:(bool(g.L[d]&old),g.L[d].bit_count(),g.P[d]))
        ds=[d for d in ds if g.L[d].bit_count()<=35][:32]
        if not ds: break
        support={}
        need=defaultdict(list)
        for d in ds:
            pin=g.L[d]&old
            neigh=translate(pin,g.R)
            support[d]=[neigh if d in a else (g.full if pin else 0) for a in g.A]
            for j in bits(g.L[d]&~old): need[j].append(d)
        base=g.L[:]
        own=base[:]
        for j,targets in need.items():
            if monotonic()>limit: return False
            t=g.T[j-n]
            q=Game(add(g.G,t),g.x)
            stats["lifts"]+=1
            emb=[q.ix[p] for p in g.P]
            img=list(range(n))+[j]+[g.ids[u&old] for u in q.T]
            pre=[0]*(n+len(g.T))
            for a,b in enumerate(img): pre[b]|=1<<a
            seeds={s:translate(s,pre) for s in set(base)}
            for i,d1 in enumerate(emb): q.L[d1]&=seeds[base[i]]
            if not q.prune():
                for i in range(N): own[i]&=~(1<<j)
                continue
            pinbit=1<<n
            v=[q.L[i] for i in emb]
            for i,s in enumerate(v):
                if not s&pinbit: own[i]&=~(1<<j)
            targets=[d for d in targets if v[d]&pinbit]
            if not targets: continue
            image=[1<<k for k in img]
            proj={s:translate(s,image) for s in set(v)}
            adj={s:translate(s&q.R[n],image) for s in set(v)}
            for d in targets:
                row=support[d]
                for i,s in enumerate(v):
                    row[i] |= adj[s] if d in g.A[i] else proj[s]
        for row in support.values():
            for i,s in enumerate(row): own[i]&=s
        g.L=own
        if not g.prune():
            stats["support contradiction"]+=1
            return True
        if g.L==base: break
    if not depth or monotonic()>limit: return False
    # Prefer the smallest all-outside opening; the alternatives below are
    # exhaustive even when a type is realized by many different vertices.
    opts=[(s.bit_count(),p,i) for i,(p,s) in enumerate(zip(g.P,g.L)) if not s&old]
    if not opts: return False
    _,p,d=min(opts)
    W=tuple(g.T[j-n] for j in bits(g.L[d]))
    if len(W)>12: return False
    unresolved=[]
    for t in W:
        q=Game(add(g.G,t),g.x)
        q.prune()
        if all(q.L) and q.L[q.ix[p]]&(1<<n):
            if not refine(q,limit,depth-1,stats) and q.L[q.ix[p]]&(1<<n):
                unresolved.append(t)
        if monotonic()>limit: return False
    if n==9:
        print("root branching",g.x,"opening",p,"all masks",W,"still possible",unresolved,flush=True)
    return not unresolved

for x in (9,21):
    t0=monotonic()
    g=Game(add(B,x|192),x)
    stats=Counter()
    closed=refine(g,t0+112,1,stats)
    print("minimum common trace",x,"independent game certificate",closed,
          "live states at root",sum(s.bit_count() for s in g.L),
          "work",dict(stats),"seconds",round(monotonic()-t0,2),flush=True)
```
