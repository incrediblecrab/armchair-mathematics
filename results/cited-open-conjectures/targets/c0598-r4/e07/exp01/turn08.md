```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def crown(q):
    n=3*q+1
    G=[0]*n
    def edge(a,b):
        G[a]|=1<<b
        G[b]|=1<<a
    for i in range(q):
        for j in range(q):
            if i!=j: edge(i,q+j)
        edge(i,2*q+i); edge(q+i,2*q+i); edge(2*q+i,3*q)
        for j in range(i): edge(2*q+i,2*q+j)
    return G

def induced_paths(G,k):
    F=(1<<len(G))-1
    def go(p,avail):
        v=p[-1]
        if len(p)==k:
            if p[0]<v: yield p
        else:
            for w in bits(avail&G[v]):
                yield from go(p+(w,),avail&~G[v])
    for v in range(len(G)): yield from go((v,),F^(1<<v))

def extension_rules(G):
    # Deleting one vertex from P6 leaves P5, P4+K1, or P3+P2.
    rules={}
    def forbid(t,m): rules.setdefault(t,set()).add(m)
    for k in (3,4,5):
        for p in induced_paths(G,k):
            t=sum(1<<v for v in p)
            rem=((1<<len(G))-1)^t
            for v in p: rem&=~G[v]
            for i in (p[0],p[-1]):
                e=1<<i
                if k==5: forbid(t,e)
                else:
                    for w in bits(rem):
                        b=1<<w
                        if k==4: forbid(t|b,e|b)
                        else:
                            for u in bits(rem&G[w]): forbid(t|b|(1<<u),e|b)
    return sorted(rules.items(),key=lambda z:-len(z[1]))

def edge_rules(G):
    # Deleting two consecutive vertices from P6 leaves four core
    # vertices in two anticomplete paths with lengths 0+4,1+3,2+2.
    rules=set()
    for c in combinations(range(len(G)),4):
        t=sum(1<<v for v in c)
        for p in permutations(c):
            a,b,c1,d=p
            for split in (0,1,2):
                wanted={(p[i],p[i+1]) for i in range(3) if i+1!=split}
                if any(bool(G[p[i]]>>p[j]&1)!=((p[i],p[j]) in wanted)
                       for i in range(4) for j in range(i+1,4)): continue
                m=0 if split==0 else 1<<p[split-1]
                n=1<<p[split]
                rules.add((t,m,n)); rules.add((t,n,m))
    out={}
    for t,m,n in rules: out.setdefault(t,set()).add((m,n))
    return out

def maximal(G):
    n=len(G); H=nx.Graph()
    for off in (0,n): H.add_edges_from(combinations(range(off,off+n),2))
    H.add_edges_from((i,n+j) for i,m in enumerate(G) for j in bits(m))
    for c in nx.find_cliques(H):
        A=sum(1<<v for v in c if v<n)
        B=sum(1<<(v-n) for v in c if v>=n)
        if 0<A<B: yield A,B

def run(q):
    G=crown(q); n=len(G); F=(1<<n)-1
    star=((1<<(q+1))-1)<<(2*q)
    rules=extension_rules(G)
    types=[m for m in range(1,F+1) if m&star and not any(m&t in vals for t,vals in rules)]
    z=len(types); full=(1<<(n+z))-1
    # Robber nodes 0..n-1 are actual core vertices; n+i is any
    # exterior vertex of type i. Cops only use actual core vertices.
    N=[m|1<<v for v,m in enumerate(G)]
    R=N[:]+[(full^F)|m for m in types]
    for i,m in enumerate(types,n):
        for v in bits(m): R[v]|=1<<i
    pair_rules=edge_rules(G)
    for t,pairs in pair_rules.items():
        group={}
        for i,m in enumerate(types,n):
            k=m&t
            group[k]=group.get(k,0)|(1<<i)
        for a,b in pairs:
            excluded=group.get(b,0)
            if excluded:
                for i in bits(group.get(a,0)): R[i]&=~excluded
    assert all(R[v]>>v&1 for v in range(n+z))
    print('q',q,'extension types meeting original star',z,
          'possible type pairs (distinct, adjacent)',
          sum((r>>n).bit_count()-1 for r in R[n:])//2,flush=True)
    # A biclique of the base that dominates every type dominates every
    # extension preserving domination by the distinguished star.
    ab=[]
    for A,B in maximal(G):
        cov=0
        for v in bits(A|B): cov|=R[v]
        if cov==full: ab.append((A,B))
    def pm(m,p): return sum(1<<p[i] for i in bits(m))
    group=[tuple(layer*q+p[i] for layer in ((1,0,2) if flip else (0,1,2))
                 for i in range(q))+(3*q,) for p in permutations(range(q)) for flip in range(2)]
    seen=set(); outcomes=Counter(); ex={}
    for A,B in ab:
        if (A,B) in seen: continue
        orb={tuple(sorted((pm(A,p),pm(B,p)))) for p in group}
        seen.update(orb)
        Q=full^(A|B)
        S=[Q&~R[x] for x in range(n)]
        target={Q&~(R[a]|R[b]) for a in bits(A) for b in bits(B)}
        memo={0:0}
        def reach(m):
            if m not in memo:
                # The possible-reply graph is symmetric. Checking
                # intersections often beats OR-ing a large row set.
                if m.bit_count()<20:
                    u=0
                    for i in bits(m): u|=R[i]
                else:
                    u=sum(1<<i for i,r in enumerate(R) if r&m)
                memo[m]=u
            return memo[m]
        hist=[]
        while True:
            hist.append(sum(m.bit_count() for m in S))
            ok=[]
            for sy in S:
                u=Q
                for m in target:
                    u &= reach(sy&m)
                    if not u: break
                ok.append(u)
            T=[]
            for x,s in enumerate(S):
                for y in bits(N[x]): s&=ok[y]
                T.append(s)
            if T==S: break
            S=T
        rows=[((S[x]&~(R[a]|R[b])).bit_count(),a,b,x)
              for a in bits(A) for b in bits(B) for x in range(n)]
        low=min(rows); high=max(rows)
        kind='all empty' if not high[0] else ('mixed' if not low[0] else 'all survive relaxation')
        outcomes[kind]+=len(orb)
        ex.setdefault(kind,(tuple(bits(A)),tuple(bits(B)),hist,low,high))
    print('robustly dominating maximal base bicliques',len(ab),'outcomes',dict(outcomes),
          'representatives (A,B,S sizes,min/max (size,a,b,x))',ex,flush=True)

for q in (4,5):
    run(q)
```
