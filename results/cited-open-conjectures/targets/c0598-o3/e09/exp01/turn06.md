```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def mask(it):
    return sum(1<<i for i in it)

def add(G,t):
    return tuple(g|((t>>i&1)<<len(G)) for i,g in enumerate(G))+(t,)

# Graph code: adjacency to lower labels, in successive rows.
def code(G,S):
    return sum(((G[v]>>u)&1)<<(j*(j-1)//2+i)
               for j,v in enumerate(S) for i,u in enumerate(S[:j]))

def decode(n,g):
    G=()
    for i in range(n):
        G=add(G,(g>>(i*(i-1)//2))&((1<<i)-1))
    return G

def flood(G,s):
    r=s&-s
    while True:
        t=r
        for i in bits(r): r|=G[i]&s
        if r==t: return r

P6=set()
for v in range(1<<15):
    if v.bit_count()!=5: continue
    E=decode(6,v)
    if sorted(m.bit_count() for m in E)==[1,1,2,2,2,2] and flood(E,63)==63:
        P6.add(v)
assert len(P6)==360
one=defaultdict(set)
two=defaultdict(set)
for g in P6:
    one[g&1023].add(g>>10)
    if g>>14: two[g&63].add(((g>>6)&15,(g>>10)&15))

@lru_cache(None)
def scatter(S):
    return tuple(mask(S[i] for i in bits(m)) for m in range(1<<len(S)))

def types(G,eligible):
    n=len(G)
    ok=bytearray(eligible(m) for m in range(1<<n))
    for S in comb(range(n),5):
        e=scatter(S)
        free=scatter(tuple(i for i in range(n) if i not in S))
        for t in one[code(G,S)]:
            for f in free: ok[e[t]|f]=0
    return tuple(i for i,x in enumerate(ok) if x)

def game(G,T):
    n=len(G)
    h=n+len(T)
    allr=(1<<h)-1
    ext=allr^((1<<n)-1)
    R=[g|(1<<i)|mask(n+j for j,t in enumerate(T) if t>>i&1) for i,g in enumerate(G)]
    R.extend(t|ext for t in T)
    for S in comb(range(n),4):
        exc=two[code(G,S)]
        if not exc: continue
        emb=scatter(S)
        ix={v:i for i,v in enumerate(emb)}
        groups=[[] for _ in emb]
        for j,t in enumerate(T): groups[ix[t&emb[-1]]].append(n+j)
        gm=[mask(row) for row in groups]
        for u,v in exc:
            for j in groups[u]: R[j]&=~gm[v]
    for j in range(n,h): R[j]|=1<<j
    P=list(cwr(range(n),3))
    ix={p:i for i,p in enumerate(P)}
    M=[tuple(bits(g|(1<<i))) for i,g in enumerate(G)]
    A=[[ix[q] for q in sorted({tuple(sorted(q)) for q in product(*(M[i] for i in p))})] for p in P]
    live=[allr&~(R[i]|R[j]|R[k]) for i,j,k in P]
    hist=[]
    while True:
        hist.append(sum(s.bit_count() for s in live))
        if 0 in live: return P[live.index(0)],hist
        cache={}
        for s in set(live):
            reach=0
            for j in bits(s):
                reach|=R[j]
                if reach==allr: break
            cache[s]=reach
        reach=[cache[s] for s in live]
        nxt=[]
        for i,s in enumerate(live):
            for d in A[i]:
                s&=reach[d]
                if not s: break
            nxt.append(s)
        if nxt==live: return None,hist
        live=nxt

@lru_cache(None)
def canon(n,k):
    G=decode(n,k)
    return min(code(G,p) for p in permutations(range(n)))

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
B=C+(0,0)
def roots():
    D=[scatter(tuple((h+e*i)%6 for i in range(6))) for h in range(6) for e in (-1,1)]
    for common in (True,False):
        flag=192 if common else 64
        singles=[t&63 for t in types(B,lambda m:bool(m&63)) if t&192==flag]
        for x in singles:
            if min(t[x] for t in D)!=x: continue
            G=add(B,x|flag)
            if common:
                yield (x,),G,True
                continue
            for t in types(G,lambda m:bool(m&63) and m&192==128):
                y=t&63
                if (x,y)==min(tuple(sorted((d[x],d[y]))) for d in D):
                    yield (x,y,t>>8),add(G,t),False

def best5(G,T):
    n=len(G)
    best=None
    for S in comb(range(n),5):
        s=mask(S)
        if flood(G,s)!=s: continue
        cover=s
        for i in S: cover|=G[i]
        if cover!=(1<<n)-1: continue
        W=tuple(t for t in T if not t&s)
        if best is None or len(W)<len(best[1]):
            best=S,W
            if not W: break
    return best

shapes=Counter()
minimal=set()
events=Counter()
def audit(key,G,common,path):
    assert not any(code(G,S) in P6 for S in comb(range(len(G)),6))
    T=types(G,lambda t:bool(t&63) and (common or t&192!=192))
    S,W=best5(G,T)
    if not W:
        events[len(path),"dom"]+=1
        shapes[canon(5,code(G,S))]+=1
        for d in range(1,6):
            for Z in comb(S,d):
                if flood(G,mask(Z))==mask(Z): minimal.add((d,canon(d,code(G,Z))))
        if len(path)==2: print("depth-two leaf",key,path,"forced set",S)
        return
    p,h=game(G,T)
    if p is not None:
        events[len(path),"game"]+=1
        print("game leaf",key,path,"types",len(T),"winning opening",p,"state counts",h)
        return
    events[len(path),"branch"]+=1
    for t in W: audit(key,add(G,t),common,path+(t,))

for key,G,common in roots(): audit(key,G,common,())
print("audited tree",dict(events))
print("forced five-set canonical codes and leaf frequencies",sorted(shapes.items()))
print("possible shapes after minimizing within a forced set",sorted(minimal))
```


