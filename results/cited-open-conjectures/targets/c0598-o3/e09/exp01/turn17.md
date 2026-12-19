```python
from itertools import combinations as cb, combinations_with_replacement as cwr, product
from functools import lru_cache
from collections import Counter, defaultdict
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
    return sum((G[v]>>u&1) << (j*(j-1)//2+i) for j,v in enumerate(S) for i,u in enumerate(S[:j]))

bad1,bad2=defaultdict(set),defaultdict(set)
for edges in cb(range(15),5):
    e=mask(edges)
    H=()
    for i in range(6): H=add(H,(e>>(i*(i-1)//2))&((1<<i)-1))
    if sorted(m.bit_count() for m in H)!=[1,1,2,2,2,2]: continue
    seen=1
    for _ in range(5):
        for i in bits(seen): seen|=H[i]
    if seen!=63: continue
    bad1[e&1023].add(e>>10)
    if e>>14: bad2[e&63].add(((e>>6)&15,(e>>10)&15))
assert sum(map(len,bad1.values()))==360

@lru_cache(None)
def scatter(S):
    return tuple(mask(S[i] for i in bits(m)) for m in range(1<<len(S)))

@lru_cache(None)
def projections(n,k):
    return [(S,scatter(S),scatter(tuple(i for i in range(n) if i not in S)) if k==5 else ())
            for S in cb(range(n),k)]

def feasible(G,pred):
    n=len(G)
    ok=bytearray(pred(t) for t in range(1<<n))
    for S,e,free in projections(n,5):
        for b in bad1[code(G,S)]:
            v=e[b]
            for f in free: ok[v|f]=0
    return tuple(i for i,b in enumerate(ok) if b)

D=[scatter(tuple((h+e*i)%6 for i in range(6))) for h in range(6) for e in (-1,1)]
C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
B=C+(0,0)

@lru_cache(None)
def pair(x,y):
    return min(tuple(sorted((d[x],d[y]))) for d in D)

def rank(k):
    return sum(i.bit_count() for i in k[:2]),k

def roots():
    singles=feasible(B,lambda t:bool(t&63) and t&192==192)
    for x in sorted({min(d[t&63] for d in D) for t in singles}):
        yield (x,),add(B,x|192)
        H=add(B,x|64)
        for t in feasible(H,lambda t:bool(t&63) and t&192==128):
            y=t&63
            if (x,y)==pair(x,y): yield (x,y,t>>8),add(H,t)

def admissible(k,t):
    z=t&63
    if not z: return False
    f=t&192
    if len(k)==1:
        return f!=192 or rank((min(d[z] for d in D),))>=rank(k)
    x,y,e=k
    if f==192: return False
    if f==64: return rank(pair(z,y)+(t>>9&1,))>=rank(k)
    if f==128: return rank(pair(x,z)+(t>>8&1,))>=rank(k)
    return True

@lru_cache(None)
def places(n):
    P=list(cwr(range(n),3))
    return P,{p:i for i,p in enumerate(P)}

class Game:
    def __init__(self,G,T):
        self.G,self.T=G,T
        n=self.n=len(G)
        self.old=(1<<n)-1
        full=self.full=(1<<(n+len(T)))-1
        R=[g|(1<<i)|mask(n+j for j,t in enumerate(T) if t>>i&1) for i,g in enumerate(G)]
        R.extend(t|(full^self.old) for t in T)
        for S,e,_ in projections(n,4):
            exc=bad2[code(G,S)]
            if not exc: continue
            idx={v:i for i,v in enumerate(e)}
            groups=[[] for _ in e]
            for j,t in enumerate(T): groups[idx[t&e[-1]]].append(n+j)
            gm=[mask(row) for row in groups]
            ban=[0]*16
            for u,v in exc: ban[u]|=gm[v]
            for u,row in enumerate(groups):
                if ban[u]:
                    keep=~ban[u]
                    for j in row: R[j]&=keep
        for j in range(n,n+len(T)): R[j]|=1<<j
        self.R=R
        P,self.ix=places(n)
        self.P=P
        M=[tuple(bits(g|(1<<i))) for i,g in enumerate(G)]
        self.A=[tuple({self.ix[tuple(sorted(q))] for q in product(*(M[i] for i in p))}) for p in P]
        self.L=[full&~(R[i]|R[j]|R[k]) for i,j,k in P]

    def prune(self,anchor=None):
        d,r=anchor or (0,0)
        while all(self.L) and (anchor is None or self.L[d]>>r&1):
            E={}
            for s in set(self.L):
                m=0
                for j in bits(s):
                    m|=self.R[j]
                    if m==self.full: break
                E[s]=m
            reach=[E[s] for s in self.L]
            out=[]
            for s,A in zip(self.L,self.A):
                for i in A:
                    s&=reach[i]
                    if not s: break
                out.append(s)
            if out==self.L: return True
            self.L=out
        return False

def lift(g,t,allowed):
    H=add(g.G,t)
    return Game(H,feasible(H,lambda u:u&g.old in allowed))

def openings(g):
    return sorted((s.bit_count(),p,tuple(g.T[j-g.n] for j in bits(s)))
                  for p,s in zip(g.P,g.L) if not s&g.old)

def anchored(g,p,r,stop):
    n=g.n
    a=g.ix[p],r
    if not g.prune(a): return True,0,0
    allowed=set(g.T)
    ids={t:i+n for i,t in enumerate(g.T)}
    emb=[places(n+1)[1][z] for z in g.P]
    checks=0
    for sweep in range(5):
        old=g.L[:]
        banned=0
        # First query types that can supply an otherwise mandatory opening
        # or a reply to a legal challenge to the anchored robber.
        priority=Counter()
        possible=[s for s in g.L if not s&g.old]
        possible.extend(g.L[i]&g.R[r] for i in g.A[a[0]])
        for s in possible:
            if not s&g.old and 0<s.bit_count()<=24:
                for j in bits(s): priority[j]+=25-s.bit_count()
        for t in sorted(allowed,key=lambda t:(-priority[ids[t]],t)):
            if monotonic()>stop: return False,sweep,checks
            j=ids[t]
            q=lift(g,t,allowed)
            checks+=1
            pre=[0]*(n+len(g.T))
            for u,v in enumerate(list(range(n))+[j]+[ids[w&g.old] for w in q.T]):
                pre[v]|=1<<u
            seeds={}
            for i,e in enumerate(emb):
                s=g.L[i]
                if s not in seeds:
                    v=0
                    for k in bits(s): v|=pre[k]
                    seeds[s]=v
                q.L[e]&=seeds[s]
            if not q.prune((emb[a[0]],r)):
                allowed.remove(t)
                banned+=1
                for i in range(len(g.L)): g.L[i]&=~(1<<j)
            else:
                for i,e in enumerate(emb):
                    if not q.L[e]>>n&1: g.L[i]&=~(1<<j)
            if checks%8==0 and not g.prune(a): return True,sweep+1,checks
        if not g.prune(a): return True,sweep+1,checks
        if not banned and g.L==old: break
    return False,sweep+1,checks

t0=monotonic()
stats=Counter()
hard=[]
for k,G in roots():
    g=Game(G,feasible(G,lambda t:admissible(k,t)))
    side="common" if len(k)==1 else "disjoint"
    if not g.prune():
        stats[side,"empty opening"]+=1
        continue
    choices=openings(g)
    allowed=set(g.T)
    live={}
    for _,p,W in choices:
        for t in W:
            if t not in live:
                q=lift(g,t,allowed)
                live[t]=q.L if q.prune() else None
            L=live[t]
            if L is not None and L[places(g.n+1)[1][p]]>>g.n&1: break
        else:
            stats[side,"pin robber"]+=1
            break
    else:
        _,p,W=choices[0]
        hard.append((k,g,p,W))
print("base census",dict(stats),"remaining",[(k,p,len(W)) for k,g,p,W in hard],flush=True)

for k,g,p,W in hard:
    outcomes=[]
    for t in W:
        q=lift(g,t,set(g.T))
        ok,sweeps,checks=anchored(q,p,g.n,t0+265)
        outcomes.append((t,ok,sweeps,checks))
    allwon=all(z[1] for z in outcomes)
    stats["common","anchored closure" if allwon else "incomplete"]+=1
    print("minimum common trace",k,"opening",p,"(initial mask, closed, sweeps, extra pins)",outcomes,flush=True)
print("independent combined game audit",dict(stats),"elapsed",round(monotonic()-t0,2))
```
