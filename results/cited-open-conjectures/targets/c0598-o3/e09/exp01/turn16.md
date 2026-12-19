```python
from itertools import combinations as choose, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic

def indices(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def mask(it):
    return sum(1 << i for i in it)

def append(G,m):
    return tuple(g | ((m>>i&1)<<len(G)) for i,g in enumerate(G))+(m,)

def graphcode(G,S):
    return sum((G[v]>>u&1) << (j*(j-1)//2+i) for j,v in enumerate(S) for i,u in enumerate(S[:j]))

def connected(G,m):
    reach=m&-m
    while True:
        t=reach
        for i in indices(t): reach |= G[i]&m
        if t==reach: return t==m

# Independently recognize P6 by its degree multiset and connectedness.
bad=[set() for _ in range(1024)]
for edges in choose(range(15),5):
    e=mask(edges)
    H=()
    for i in range(6):
        H=append(H,(e>>(i*(i-1)//2))&((1<<i)-1))
    if sorted(r.bit_count() for r in H)==[1,1,2,2,2,2] and connected(H,63):
        bad[e&1023].add(e>>10)
assert sum(map(len,bad))==360

@lru_cache(None)
def scatter(S):
    return tuple(mask(S[i] for i in indices(m)) for m in range(1<<len(S)))

@lru_cache(None)
def fives(n):
    return [(S,scatter(S),scatter(tuple(i for i in range(n) if i not in S))) for S in choose(range(n),5)]

def types(G,common):
    n=len(G)
    ok=bytearray(bool(t&63) and (common or t&192!=192) for t in range(1<<n))
    for S,emb,free in fives(n):
        for v in bad[graphcode(G,S)]:
            k=emb[v]
            for f in free: ok[k|f]=0
    return tuple(t for t,x in enumerate(ok) if x)

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
B=C+(0,0)
D=[scatter(tuple((h+e*i)%6 for i in range(6))) for h in range(6) for e in (-1,1)]

def cores():
    for common in (True,False):
        flag=192 if common else 64
        singles=[t&63 for t in types(B,common) if t&192==flag]
        for x in singles:
            if x!=min(d[x] for d in D): continue
            H=append(B,x|flag)
            if common:
                yield (x,),H,True
                continue
            for t in types(H,False):
                y=t&63
                if t&192==128 and (x,y)==min(tuple(sorted((d[x],d[y]))) for d in D):
                    yield (x,y,t>>8),append(H,t),False

def best(G,T):
    n=len(G)
    whole=(1<<n)-1
    best=None
    for S in choose(range(n),5):
        s=mask(S)
        dom=s
        for i in S: dom|=G[i]
        if dom!=whole or not connected(G,s): continue
        W=tuple(t for t in T if t&s==0)
        if best is None or len(W)<len(best[1]):
            best=S,W
            if not W: break
    return best

start=monotonic()
stats=Counter()
deeper=[]
def visit(key,G,common,path):
    if len(path)>4 or monotonic()-start>160:
        stats[len(path),"cutoff"]+=1
        return
    T=types(G,common)
    b=best(G,T)
    if b is None:
        stats[len(path),"no five-set"]+=1
        deeper.append((key,path,len(T),"no five-set"))
        return
    S,W=b
    if not W:
        stats[len(path),"forced five-set"]+=1
        return
    stats[len(path),"branch"]+=1
    if key in ((27,45,1),(27,47,1),(31,55,1)):
        deeper.append((key,path,len(T),S,W))
    for t in W: visit(key,append(G,t),common,path+(t,))

for key,G,common in cores(): visit(key,G,common,())
print("Five-set witness tree, with no game-based pruning or minimum-trace restrictions:",dict(stats))
print("Details at the three previously game-closed roots (and any failures):")
for row in deeper[:60]: print(row)
print("detail rows",len(deeper),"elapsed",round(monotonic()-start,2))
```
