```python
# Verify the implication used at the 142 domination leaves without assuming
# the prior research log's connected-domination result.
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import time

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(it):
    return sum(1 << i for i in it)

def add(G,t):
    return tuple(g | ((t>>i&1)<<len(G)) for i,g in enumerate(G))+(t,)

def decode(n,g):
    G=()
    for i in range(n):
        G=add(G,(g>>(i*(i-1)//2))&((1<<i)-1))
    return G

def code(G,S):
    return sum(((G[v]>>u)&1)<<(j*(j-1)//2+i)
               for j,v in enumerate(S) for i,u in enumerate(S[:j]))

def connected(G,s):
    r=s&-s
    while True:
        t=r
        for i in bits(r): r|=G[i]&s
        if r==t: return r==s

P6=set()
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E=[0]*6
    for i,j in zip(p,p[1:]):
        E[i]|=1<<j
        E[j]|=1<<i
    P6.add(code(E,range(6)))
assert len(P6)==360
one,two=defaultdict(set),defaultdict(set)
for g in P6:
    one[g&1023].add(g>>10)
    if g>>14: two[g&63].add(((g>>6)&15,(g>>10)&15))

@lru_cache(None)
def scatter(S):
    return tuple(mask(S[i] for i in bits(m)) for m in range(1<<len(S)))

def types(G,k):
    n=len(G)
    ok=bytearray(bool(t&((1<<k)-1)) for t in range(1<<n))
    for S in comb(range(n),5):
        pats=one[code(G,S)]
        if not pats: continue
        e=scatter(S)
        free=scatter(tuple(j for j in range(n) if j not in S))
        for p in pats:
            for f in free: ok[e[p]|f]=0
    return tuple(i for i,v in enumerate(ok) if v)

def private_cores(k,d):
    D=decode(k,d)
    u=(1<<k)-1
    # In an inclusion-minimal connected dominating set, deleting a non-cut
    # vertex leaves a connected set which must miss an outside private vertex.
    parents=tuple(i for i in range(k) if connected(D,u^(1<<i)))
    sym=[tuple(parents.index(p[i]) for i in parents)
         for p in permutations(range(k)) if code(D,p)==d]
    l=len(parents)
    for j in range(1<<(l*(l-1)//2)):
        J=decode(l,j)
        if any(code(J,p)<j for p in sym): continue
        G=D
        for i,v in enumerate(parents):
            G=add(G,(1<<v)|((J[i]&((1<<i)-1))<<k))
        if not any(code(G,S) in P6 for S in comb(range(len(G)),6)):
            yield j,G

class Game:
    def __init__(self,G,T):
        n=len(G)
        h=n+len(T)
        allr=(1<<h)-1
        ext=allr^((1<<n)-1)
        R=[g|(1<<i)|mask(n+j for j,t in enumerate(T) if t>>i&1) for i,g in enumerate(G)]
        R.extend(t|ext for t in T)
        for S in comb(range(n),4):
            exc=two[code(G,S)]
            if not exc: continue
            e=scatter(S)
            ix={v:i for i,v in enumerate(e)}
            groups=[[] for _ in e]
            for j,t in enumerate(T): groups[ix[t&e[-1]]].append(n+j)
            gm=[mask(row) for row in groups]
            for a,b in exc:
                if gm[b]:
                    for i in groups[a]: R[i]&=~gm[b]
        for j in range(n,h): R[j]|=1<<j
        P=list(cwr(range(n),3))
        ix={p:i for i,p in enumerate(P)}
        M=[tuple(bits(g|(1<<i))) for i,g in enumerate(G)]
        self.A=[tuple(sorted({ix[tuple(sorted(q))] for q in product(*(M[i] for i in p))}))
                for p in P]
        self.init=[allr&~(R[i]|R[j]|R[k]) for i,j,k in P]
        self.R,self.n,self.allr,self.P=R,n,allr,P

    def solve(self,allow,init=None):
        live=[s&allow for s in (self.init if init is None else init)]
        if 0 in live: return None
        while True:
            cache={}
            for s in set(live):
                m=0
                for j in bits(s):
                    m|=self.R[j]
                    if m&allow==allow: break
                cache[s]=m
            reach=[cache[s] for s in live]
            nxt=[]
            for s,A in zip(live,self.A):
                for d in A:
                    s&=reach[d]
                    if not s: return None
                nxt.append(s)
            if live==nxt: return live
            live=nxt

    def cut(self,live,T,k):
        # If deleting every type in W yields a winning opening, an actual
        # counterexample must realize at least one member of W.
        n=self.n
        cut=self.allr^((1<<n)-1)
        assert self.solve(self.allr^cut,live) is None
        ids=sorted(range(len(T)),key=lambda i:((T[i]&((1<<k)-1)).bit_count(),
                                                T[i]&((1<<k)-1),T[i]))
        def thin(ids):
            nonlocal cut
            group=mask(n+i for i in ids)
            smaller=cut&~group
            if self.solve(self.allr^smaller,live) is None:
                cut=smaller
            elif len(ids)>1:
                h=len(ids)//2
                thin(ids[:h])
                thin(ids[h:])
        thin(ids)
        assert self.solve(self.allr^cut,live) is None
        return tuple(T[i-n] for i in bits(cut))

# These are exactly the order-4 and order-5 possibilities from the audited
# leaves. A dominating set of order at most three is itself a winning opening.
shapes={4:(11,13,15,30,31,63),
        5:(87,94,95,119,127,222,223,235,236,237,239,254,255,507,511)}
t0=time.monotonic()
rows=[]
for k,ds in shapes.items():
    for d in ds:
        wins=0
        residual=[]
        for j,G in private_cores(k,d):
            T=types(G,k)
            game=Game(G,T)
            live=game.solve(game.allr)
            if live is None:
                wins+=1
            else:
                residual.append(j)
                rows.append(((k,d,j),G,T,game,live))
        print("minimal shape",k,d,"direct wins",wins,"residual private graphs",residual,flush=True)

todo=[]
for key,G,T,game,live in rows:
    W=game.cut(live,T,key[0])
    todo.append((key,G,W))
    print("required witness",key,"of",len(T),"types: cut size",len(W),
          "masks",W if len(W)<=24 else W[:8],flush=True)

count=Counter()
hard=[]
for key,G,W in todo:
    for t in W:
        if time.monotonic()-t0>235:
            count["not processed"]+=1
            continue
        H=add(G,t)
        U=types(H,key[0])
        game=Game(H,U)
        live=game.solve(game.allr)
        if live is None:
            count["winning opening after pin"]+=1
        else:
            count["residual after pin"]+=1
            hard.append((key,t,len(U),sum(s.bit_count() for s in live)))
print("root residuals",len(rows),"one-pin totals",dict(count))
print("unresolved (core, added mask, types, abstract states)",hard[:40])
print("seconds",round(time.monotonic()-t0,2))
```
