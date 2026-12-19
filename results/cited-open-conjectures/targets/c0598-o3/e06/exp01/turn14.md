```python
from itertools import combinations
from functools import lru_cache, reduce
from operator import or_
from collections import Counter
import networkx as nx

def bfs_canonical(g):
    n=len(g)
    def refine(P):
        while True:
            R=[]
            for cell in P:
                groups={}
                for x in cell:
                    key=tuple((g[x]&s).bit_count() for s in masks)
                    groups.setdefault(key,[]).append(x)
                R.extend(tuple(groups[k]) for k in sorted(groups))
            if len(R)==len(P):
                return R
            P=R
            masks[:]=[sum(1<<i for i in c) for c in P]
    def twins(x,y):
        return not ((g[x]^g[y]) & ~((1<<x)|(1<<y)))
    def search(P):
        masks[:]=[sum(1<<i for i in c) for c in P]
        P=refine(P)
        i=next((j for j,c in enumerate(P) if any(not twins(c[0],x) for x in c)),None)
        if i is None:
            v=[x for c in P for x in c]
            return tuple(sum(((g[x]>>y)&1)<<j for j,y in enumerate(v)) for x in v)
        c=P[i]
        chosen=[]
        best=None
        for x in c:
            if any(twins(x,y) for y in chosen):
                continue
            chosen.append(x)
            h=search(P[:i]+[(x,),tuple(y for y in c if y!=x)]+P[i+1:])
            if best is None or h<best:
                best=h
        return best
    masks=[]
    return search([tuple(range(n))])

def add(g,t):
    n=len(g)
    return tuple(m|(((t>>i)&1)<<n) for i,m in enumerate(g))+(t,)

def p6(g):
    def dfs(v,av,left):
        z=g[v]&av
        if left==1:
            return bool(z)
        while z:
            b=z&-z
            if dfs(b.bit_length()-1,av&~g[v],left-1):
                return True
            z^=b
        return False
    return any(dfs(i,((1<<len(g))-1)^(1<<i),5) for i in range(len(g)))

# For each five-set and its internal edge mask, precompute precisely the
# extension traces which form P6 on this set plus the new vertex.
@lru_cache(None)
def tables(n):
    limit=1<<n
    allT=(1<<limit)-1
    edge=[sum(1<<t for t in range(limit) if t>>i&1) for i in range(n)]
    patterns=[]
    for code in range(1024):
        h=[0]*5
        for j,(u,v) in enumerate(combinations(range(5),2)):
            if code>>j&1:
                h[u]|=1<<v
                h[v]|=1<<u
        patterns.append([t for t in range(1,32) if t.bit_count()<=2 and p6(add(h,t))])
    data=[]
    for c in combinations(range(n),5):
        val=[sum(1<<s for s in range(limit)
                 if all((s>>x&1)==(t>>i&1) for i,x in enumerate(c)))
             for t in range(32)]
        data.append((tuple(combinations(c,2)),
                     tuple(reduce(or_,(val[t] for t in ps),0) for ps in patterns)))
    return allT,edge,data

def extensions(g):
    allT,edge,data=tables(len(g))
    mask=allT^1
    for pairs,bad in data:
        key=sum(((g[x]>>y)&1)<<j for j,(x,y) in enumerate(pairs))
        mask &= ~bad[key]
    return mask

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def robust(g,valid):
    # Bit t of W[z,r] is the one-mobile-cop, freely retargeted singleton
    # game on extension t. Both players may pass. This relaxes the robber's
    # challenges for ANY dominating complete join, regardless of its order.
    n=len(g)
    _,edge,_=tables(n)
    M=[[valid if (x==y or g[x]>>y&1) else 0 for y in range(n)]+[edge[x]&valid]
       for x in range(n)]
    M.append([edge[i]&valid for i in range(n)]+[valid])
    mov=[[(j,s) for j,s in enumerate(row) if s] for row in M]
    W=[[valid^s for s in row] for row in M]
    while True:
        good=[]
        for row in W:
            new=[]
            for options in mov:
                one=two=0
                for j,s in options:
                    v=s & row[j]
                    two |= one & v
                    one |= v
                new.append(two)
            good.append(new)
        U=[]
        for x,row in enumerate(W):
            new=row[:]
            for y,s in mov[x]:
                for r in range(n+1):
                    new[r] &= ~s | good[y][r]
            U.append(new)
        if W==U:
            return reduce(or_,(v for row in W for v in row),0)
        W=U

seven=set()
for G in nx.graph_atlas_g():
    if len(G)==7 and nx.is_connected(G):
        g=tuple(sum(1<<j for j in G[i]) for i in range(7))
        if not p6(g):
            seven.add(bfs_canonical(g))
eight=set()
for g in seven:
    for t in bits(extensions(g)):
        eight.add(bfs_canonical(add(g,t)))
print("connected unlabelled P6-free: orders 7,8",len(seven),len(eight),flush=True)
results=set()
tested=hit=0
for g in sorted(eight):
    V=extensions(g)
    tested+=V.bit_count()
    R=robust(g,V)
    hit+=R.bit_count()
    for t in bits(R):
        h=add(g,t)
        assert not p6(h)
        results.add(bfs_canonical(h))
hist=Counter()
for h in results:
    hist[sum(x.bit_count() for x in h)//2]+=1
print("order 9 rooted P6-free extensions, rooted point survivors, nonisomorphic point survivors",
      tested,hit,len(results),"survivors by edges",sorted(hist.items()),flush=True)
print("canonical adjacency masks",sorted(results),flush=True)
```
