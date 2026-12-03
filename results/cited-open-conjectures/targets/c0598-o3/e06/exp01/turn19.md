```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce, lru_cache
from operator import or_, and_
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

def paths(g,k,first=False):
    f=(1<<len(g))-1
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
    if first:
        return any(dfs(i,f^(1<<i),k-1) for i in range(len(g)))
    return sum(dfs(i,f^(1<<i),k-1) for i in range(len(g)))//2

def fixed(g,k,A=(),B=()):
    n=len(g)
    f=(1<<n)-1
    N=[t|1<<i for i,t in enumerate(g)]
    C=[c for c in combinations_with_replacement(range(n),k)
       if (not A or any(i in A for i in c)) and (not B or any(i in B for i in c))]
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
        U=[w&reduce(and_,(R[j] for j in js)) if w else 0 for w,js in zip(W,L)]
        if W==U:
            break
        W=U
    challenges=0
    for i,w in enumerate(W):
        for r in bits(w):
            assert all(W[j]&N[r] for j in L[i])
            challenges+=len(L[i])
    return len(C),hist,challenges

def make(g,a,bs,mask):
    q=len(g)
    h=augment(g,a)
    for i,t in enumerate(bs):
        u=t|(1<<q)
        for k,(x,y) in enumerate(((0,1),(0,2),(1,2))):
            if y==i and mask>>k&1:
                u|=1<<(q+1+x)
        h=augment(h,u)
    return h

def missed_holes(g,t):
    Q=[v for v in range(len(g)) if not (t>>v&1)]
    counts=[]
    for k in (4,5,6):
        count=0
        for c in combinations(Q,k):
            m=sum(1<<v for v in c)
            if any((g[v]&m).bit_count()!=2 for v in c):
                continue
            seen=1<<c[0]
            for _ in range(k):
                seen|=reduce(or_,(g[v]&m for v in bits(seen)),0)
            count+=(seen==m)
        counts.append(count)
    return tuple(counts)

rook=tuple(sum(1<<j for j in range(9) if i!=j and
               (i//3==j//3 or i%3==j%3)) for i in range(9))
stars=tuple(sum(1<<i for i in range(9) if (i//3+i%3)%3==s) for s in range(3))
h=make(rook,0,stars,0)
print("rook: row-major star masks, P5,P6, missed holes C4/C5/C6 per guard pair",
      stars,paths(h,5),paths(h,6),[missed_holes(rook,t) for t in stars],
      "restricted three; unrestricted two; unrestricted three (openings, history, challenges)",
      fixed(h,3,(9,),(10,11,12)),fixed(h,2),fixed(h,3),flush=True)

def scan(g):
    q=len(g)
    f=(1<<q)-1
    N=[t|1<<i for i,t in enumerate(g)]
    opts=[tuple(bits(h)) for h in N]
    reach=[sum(1<<i for i,h in enumerate(N) if h&w) for w in range(f+1)]
    two=[sum(1<<i for i,h in enumerate(N) if (h&w).bit_count()>=2) for w in range(f+1)]
    # The singleton guard always covers a, not just on a chosen turn.
    # In addition, the other guard can target any one residual vertex,
    # or enforce any chosen B trace, by crossing the join in one move.
    def live(a,targets):
        W=[f&~(t|a) for t in N]
        while all(W):
            R=[two[w]&reduce(and_,(reach[w&~t] for t in targets),f) for w in W]
            U=[w&reduce(and_,(R[j] for j in js)) for w,js in zip(W,opts)]
            if U==W:
                return all(all(w&~t for t in targets) for w in W)
            W=U
        return False

    roots=[a for a in range(f+1) if live(a,()) and not paths(augment(g,a),6,True)]
    G=nx.Graph()
    G.add_nodes_from(range(q))
    G.add_edges_from((i,j) for i,t in enumerate(g) for j in bits(t) if i<j)
    autos=[]
    for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        tab=[0]*(f+1)
        for t in range(1,f+1):
            b=t&-t
            tab[t]=tab[t^b]|1<<p[b.bit_length()-1]
        autos.append(tab)
    stats=Counter()
    first={}
    for a in roots:
        if min(p[a] for p in autos)!=a:
            continue
        grp=[p for p in autos if p[a]==a]
        base=augment(g,a)
        S=[t for t in range(1,f) if t&~a and live(a,(t,)) and
           not paths(augment(base,t|1<<q),6,True)]
        seen=set()
        for b in S:
            if min(p[b] for p in grp)!=b:
                continue
            for c,d in combinations((t for t in S if t>b),2):
                bs=(b,c,d)
                if (b|c|d|a)!=f or not (b&~(c|d|a) and c&~(b|d|a) and d&~(b|c|a)):
                    continue
                if bs in seen:
                    continue
                seen.update(tuple(sorted((p[b],p[c],p[d]))) for p in grp)
                if not live(a,bs):
                    continue
                stats["surviving trace templates"]+=1
                for m in range(8):
                    h=make(g,a,bs,m)
                    if paths(h,6,True):
                        continue
                    op,rh,ch=fixed(h,3,(q,),tuple(range(q+1,q+4)))
                    if rh[-1][1]!=op:
                        stats["restricted capture"]+=1
                        continue
                    u,uh,_=fixed(h,3)
                    v,vh,_=fixed(h,2)
                    tag=("unrestricted evasion" if uh[-1][1]==u else
                         "c=3" if vh[-1][1]==v else "c<=2")
                    stats[tag]+=1
                    stats["restricted evaders with nonblank singleton"]+=bool(a)
                    if tag not in first:
                        first[tag]=(a,bs,m,paths(h,5),paths(h,6),op,rh,ch,uh,vh)
    return stats,first

total=Counter()
ev=[]
for i,g in enumerate(cores):
    r,ex=scan(g)
    total.update(r)
    if ex:
        ev.append(i)
    print("order-nine core",i,"1+3",dict(r),"first evaders",ex,flush=True)
print("COMPLETE: 38 cores; 1+3 totals",dict(total),"restricted-evasion core indices",ev,flush=True)
```
