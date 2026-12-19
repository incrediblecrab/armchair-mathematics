```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(G,m):
    b = 1 << len(G)
    return tuple(s | (b if m>>i&1 else 0) for i,s in enumerate(G))+(m,)

def p6(G):
    def go(x,avail,left):
        z = avail & G[x]
        if left == 1: return bool(z)
        nxt = avail & ~G[x]
        return any(go(v,nxt,left-1) for v in bits(z))
    return any(go(x,((1<<len(G))-1)^(1<<x),5) for x in range(len(G)))

def anchored(G,A,B):
    n=len(G); N=[m|1<<v for v,m in enumerate(G)]
    Q=((1<<n)-1) ^ (A|B)
    targets={Q&~(N[a]|N[b]) for a in bits(A) for b in bits(B)}
    S=[Q&~m for m in N]
    memo={0:0}
    def reach(m):
        if m not in memo: memo[m]=reach(m&(m-1))|N[(m&-m).bit_length()-1]
        return memo[m]
    hist=[]
    while True:
        hist.append(sum(m.bit_count() for m in S))
        ok=[]
        for sy in S:
            u=Q
            for t in targets:
                u &= reach(t&sy)
                if not u: break
            ok.append(u)
        T=[]
        for x,s in enumerate(S):
            for y in bits(N[x]):
                s &= ok[y]
                if not s: break
            T.append(s)
        if T==S: break
        S=T
    sizes=[(m&t).bit_count() for m in S for t in targets]
    return min(sizes),max(sizes),hist

def alternatives(G):
    n=len(G); H=nx.Graph()
    for off in (0,n): H.add_edges_from(combinations(range(off,off+n),2))
    H.add_edges_from((i,n+j) for i,m in enumerate(G) for j in bits(m))
    out=Counter(); witness=None
    for c in nx.find_cliques(H):
        A=sum(1<<v for v in c if v<n)
        B=sum(1<<(v-n) for v in c if v>=n)
        if not 0<A<B: continue
        d=A|B
        for v in bits(d): d |= G[v]
        if d!=(1<<n)-1: continue
        lo,hi,h=anchored(G,A,B)
        out['lose' if lo else ('mixed' if hi else 'win')]+=1
        if not lo and witness is None: witness=(A,B,h)
    return dict(out),witness

# Generate every forbidden two-anchor footprint pattern directly from
# the 6 labeled path positions. Indices 0..3 name the core vertices;
# indices 4,5 name the new anchors.
pairs4=list(combinations(range(4),2))
bad={}
for p in permutations(range(6)):
    pos={v:i for i,v in enumerate(p)}
    def adj(u,v): return abs(pos[u]-pos[v])==1
    key=sum(1<<i for i,(u,v) in enumerate(pairs4) if adj(u,v))
    m=sum(1<<i for i in range(4) if adj(4,i))
    z=sum(1<<i for i in range(4) if adj(5,i))
    bad.setdefault(key,set()).add((m,z,int(adj(4,5))))

def experiment(label,Q):
    n=len(Q); h=1<<n; F=h-1; base=add(Q,0)
    assert not p6(base)
    masks=[m for m in range(1,F+1) if not p6(add(base,h|m))]
    # A mobile vertex x plus one guard already wins if N_Q[x] and
    # a footprint cover Q. Likewise for two footprints covering Q.
    masks=[m for m in masks if all(F&~(m|row|1<<x) for x,row in enumerate(Q))]
    t=len(masks); full=(1<<t)-1
    ok=[[full]*t for _ in range(2)]
    for c in combinations(range(n+1),4):
        key=sum(1<<i for i,(a,b) in enumerate(pairs4) if base[c[a]]>>c[b]&1)
        if key not in bad: continue
        groups=[0]*16
        for j,m in enumerate(masks):
            local=sum(1<<i for i,v in enumerate(c) if (m|h)>>v&1)
            groups[local] |= 1<<j
        for a,b,e in bad[key]:
            if groups[b]:
                for j in bits(groups[a]): ok[e][j] &= ~groups[b]
    compat=[(ok[0][j]|ok[1][j]) & sum(1<<k for k,z in enumerate(masks)
              if j!=k and m|z!=F) for j,m in enumerate(masks)]
    byv=[sum(1<<i for i,m in enumerate(masks) if m>>v&1) for v in range(n)]
    graph=nx.Graph(); graph.add_nodes_from(range(n))
    graph.add_edges_from((i,j) for i,m in enumerate(Q) for j in bits(m))
    index={m:j for j,m in enumerate(masks)}
    acts=[]
    for f in nx.isomorphism.GraphMatcher(graph,graph).isomorphisms_iter():
        acts.append([index[sum(1<<f[i] for i in bits(m))] for m in masks])
    seen=set(); counts=Counter(); examples=[]; rootfamilies=Counter()
    def solve(ids):
        key=tuple(sorted(ids))
        if key in seen: return
        seen.update(tuple(sorted(a[i] for i in ids)) for a in acts)
        counts['pair-compatible minimal covers modulo Aut(Q)']+=1
        A=h; B=((1<<len(ids))-1)<<(n+1)
        H=base
        for i in ids: H=add(H,h|masks[i])
        # Suppressing within-B mobile moves makes evasion easier, but
        # opposite anchors may still swap to any new opposite pair.
        if not anchored(H,A,B)[1]: return
        counts['cover survives suppressed within-B moves']+=1
        found=False
        def build(j,H,edgecode):
            nonlocal found
            if j==len(ids):
                counts['P6-free edge assignments of surviving covers']+=1
                lo,hi,hist=anchored(H,A,B)
                if hi:
                    counts['surviving edge assignments']+=1
                    found=True
                    out,w=alternatives(H)
                    counts['assignments with no winning alternative']+=int(w is None)
                    if len(examples)<5 or w is None:
                        examples.append(([masks[i] for i in ids],edgecode,(lo,hi,hist),out,w,
                                         H if w is None else None))
                return
            u=ids[j]
            must=0; opt=0
            for k,v in enumerate(ids[:j]):
                if not (ok[0][u]>>v&1): must |= 1<<k
                elif ok[1][u]>>v&1: opt |= 1<<k
            sub=opt
            while True:
                e=must|sub
                V=add(H,h|masks[u]|(e<<(n+1)))
                if not p6(V): build(j+1,V,edgecode+(e,))
                if sub==0: break
                sub=(sub-1)&opt
        build(0,base,())
        if found: rootfamilies[len(ids)]+=1
    def visit(ids,candidates,covered,priv):
        if covered==F:
            counts['labeled compatible minimal covers']+=1
            solve(ids); return
        piv=min(bits(F^covered),key=lambda q:(byv[q]&candidates).bit_count())
        choices=byv[piv]&candidates
        for j in bits(choices):
            candidates &= ~(1<<j)
            m=masks[j]
            pr=[p&~m for p in priv]
            if all(pr): visit(ids+(j,),candidates&compat[j],covered|m,pr+[m&~covered])
    visit((),full,0,[])
    print(label,'eligible masks',t,'automorphisms',len(acts),'counts',dict(counts),
          'root-losing cover orbits by size',dict(rootfamilies),'examples',examples,flush=True)

def model(labels,edge):
    return tuple(sum(1<<j for j,y in enumerate(labels) if i!=j and edge(x,y))
                 for i,x in enumerate(labels))

experiment('crown4',model([(a,i) for a in range(2) for i in range(4)],
                          lambda x,y:x[0]!=y[0] and x[1]!=y[1]))
experiment('rook3',model([(i,j) for i in range(3) for j in range(3)],
                         lambda x,y:x[0]==y[0] or x[1]==y[1]))
experiment('Petersen',model(list(combinations(range(5),2)),lambda x,y:not set(x)&set(y)))
```
