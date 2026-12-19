```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
import networkx as nx

cores = [
(256,496,488,484,482,286,158,94,63),(304,168,88,262,133,67,420,338,201),
(384,336,200,292,162,88,38,277,139),(384,352,336,304,140,138,134,113,15),
(384,448,352,208,296,148,14,43,23),(384,484,410,372,364,218,186,359,159),
(384,496,488,484,482,94,62,287,159),(384,496,488,484,482,286,158,95,63),
(392,324,138,69,480,464,58,53,51),(392,324,162,97,480,284,154,85,51),
(392,328,200,7,480,464,54,53,51),(392,388,98,97,480,284,156,83,51),
(400,104,480,402,105,278,150,77,45),(408,404,114,113,15,460,428,355,227),
(432,396,354,338,201,197,60,307,143),(448,304,424,340,202,198,57,53,15),
(448,416,336,304,140,74,37,19,15),(448,416,336,304,140,74,165,83,15),
(448,416,368,240,396,78,45,27,23),(448,448,416,336,168,84,43,23,15),
(448,448,416,352,224,28,27,23,15),(448,464,432,368,270,204,43,39,31),
(448,496,440,436,110,94,435,335,207),(448,496,440,436,334,206,435,111,95),
(448,496,488,484,482,286,159,95,63),(480,376,248,406,398,455,423,125,123),
(480,408,120,326,166,277,141,83,43),(480,408,120,390,102,277,149,75,43),
(480,408,344,166,102,281,149,75,39),(480,408,408,102,102,281,153,71,39),
(480,412,410,118,110,473,441,359,231),(480,464,424,340,170,85,43,23,15),
(480,480,464,432,108,27,23,271,143),(480,496,472,468,302,467,175,111,63),
(480,496,488,484,482,287,159,95,63),(482,481,504,500,492,287,159,95,63),
(496,460,458,310,489,473,183,119,63),(496,496,488,484,483,287,159,95,63)]
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def augment(g,t):
    n=len(g)
    return tuple(m|(((t>>i)&1)<<n) for i,m in enumerate(g))+(t,)

def path(g,k,first=True):
    def dfs(v,av,left):
        z=g[v]&av
        if left==1:
            return z.bit_count()
        tot=0
        for w in bits(z):
            tot+=dfs(w,av&~g[v],left-1)
            if first and tot:
                break
        return tot
    f=(1<<len(g))-1
    if first:
        return any(dfs(i,f^(1<<i),k-1) for i in range(len(g)))
    return sum(dfs(i,f^(1<<i),k-1) for i in range(len(g)))//2

def solve(g,k,A=(),B=()):
    from itertools import product
    n=len(g)
    f=(1<<n)-1
    N=[t|1<<i for i,t in enumerate(g)]
    C=[c for c in combinations_with_replacement(range(n),k) if
       (not A or any(i in A for i in c)) and (not B or any(i in B for i in c))]
    ix={c:i for i,c in enumerate(C)}
    W=[f^reduce(or_,(N[i] for i in c)) for c in C]
    opts=[tuple(bits(t)) for t in N]
    L=[tuple({ix[d] for p in product(*(opts[i] for i in c))
              if (d:=tuple(sorted(p))) in ix}) for c in C]
    @lru_cache(None)
    def reach(w):
        return reduce(or_,(N[i] for i in bits(w)),0)
    hist=[]
    while True:
        hist.append((sum(x.bit_count() for x in W),sum(bool(x) for x in W)))
        R=list(map(reach,W))
        U=[w&reduce(int.__and__,(R[j] for j in js)) if w else 0 for w,js in zip(W,L)]
        if W==U:
            return len(C),hist
        W=U

def scan(g):
    n=len(g)
    f=(1<<n)-1
    N=[v|1<<i for i,v in enumerate(g)]
    opts=[tuple(bits(v)) for v in N]
    @lru_cache(None)
    def good(t,w):
        return sum(1<<i for i,h in enumerate(N) if
                   (w&h).bit_count()>=2 and w&h&~t)
    @lru_cache(None)
    def live(t):
        W=[f^v for v in N]
        while True:
            R=[good(t,w) for w in W]
            U=[w&reduce(int.__and__,(R[y] for y in js)) for w,js in zip(W,opts)]
            if U==W:
                return any(W)
            W=U
    # In a 2+2 resistant split, deleting ANY one guard still leaves a
    # legal placement of all three cops. Each trace is therefore private
    # somewhere in Q, and no two chosen traces can coincide.
    S=[t for t in range(1,f) if live(t) and not path(augment(g,t),6)]
    @lru_cache(None)
    def pair(t,u,cross):
        if t>u:
            return pair(u,t,cross)
        return not path(augment(augment(g,t),u|(cross<<n)),6)
    allowed={t:{u for u in S if u!=t and live(t|u) and pair(t,u,1)} for t in S}
    G=nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from((i,j) for i,t in enumerate(g) for j in bits(t) if i<j)
    autos=[]
    for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        autos.append({t:sum(1<<p[i] for i in bits(t)) for t in S})
    stats=Counter()
    first={}
    seenleft=set()
    seen=set()
    for a,b in combinations(S,2):
        if (a,b) in seenleft:
            continue
        seenleft.update(tuple(sorted((p[a],p[b]))) for p in autos)
        if not (a&~b and b&~a):
            continue
        for c,d in combinations(sorted(allowed[a]&allowed[b]),2):
            D=(a,b,c,d)
            if reduce(or_,D)!=f or any(reduce(or_,D[:i]+D[i+1:])==f for i in range(4)):
                continue
            if D in seen:
                continue
            for p in autos:
                x=tuple(sorted((p[a],p[b])))
                y=tuple(sorted((p[c],p[d])))
                seen.update((x+y,y+x))
            stats["templates"]+=1
            for e in range(2):
                if not pair(a,b,e):
                    continue
                pre=augment(augment(g,a),b|(e<<n))
                pre=augment(pre,c|(3<<n))
                if path(pre,6):
                    continue
                for h in range(2):
                    if not pair(c,d,h):
                        continue
                    H=augment(pre,d|(3<<n)|(h<<(n+2)))
                    if path(H,6):
                        continue
                    stats["P6-free masks"]+=1
                    o,r=solve(H,3,(n,n+1),(n+2,n+3))
                    if r[-1][1]!=o:
                        stats["restricted capture"]+=1
                        continue
                    u,v=solve(H,3)
                    w,z=solve(H,2)
                    tag=("unrestricted evasion" if v[-1][1]==u else
                         "c=3" if z[-1][1]==w else "c<=2")
                    stats[tag]+=1
                    if tag not in first:
                        first[tag]=(D,(e,h),path(H,5,False),path(H,6,False),o,r,u,v,w,z)
    return stats,first

tot=Counter()
ev=[]
for i,g in enumerate(cores):
    r,ex=scan(g)
    tot.update(r)
    if ex:
        ev.append((i,g,ex))
    print("order-nine core",i,"2+2 split",dict(r),"first evaders",ex,flush=True)
print("COMPLETE: 38 cores; totals",dict(tot),"cores with restricted evasion",len(ev),flush=True)
```
