```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import base64, zlib, time
import numpy as np
import networkx as nx

clock = time.monotonic()
pc = np.array([i.bit_count() for i in range(16)], np.uint8)

class Colors:
    def __init__(self,n):
        w = np.zeros((1,1),np.uint8)
        for i in range(1,n):
            m = w.max(axis=1)
            w = np.concatenate([np.column_stack((w[m+1>=c],
                np.full(np.count_nonzero(m+1>=c),c,np.uint8))) for c in range(4)])
        self.w = w
        self.all = (1<<len(w))-1
        self.bit = (1<<w).astype(np.uint8)
        self.n = n

    @lru_cache(None)
    def star(self,vs):
        vs = tuple(j for j in range(self.n) if vs>>j&1)
        if len(vs)<2: return self.all
        a = pc[np.bitwise_or.reduce(self.bit[:,vs],axis=1)] >= min(3,len(vs))
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def adj(g):
    return tuple(sum(1<<j for j in g[v]) for v in range(len(g)))

def markings(nb,U):
    low = U.all
    high = []
    for v,m in enumerate(nb):
        if m.bit_count()<4: low &= U.star(m)
        else: high.append(v)
    if not low or len(high)<2: return ()
    passed = {():low}
    mark = []
    for k in (1,2,3):
        for t in combinations(high,k):
            p = passed[t[:-1]] & U.star(nb[t[-1]])
            passed[t] = p
            if k>1 and not p and all(passed[t[:i]+t[i+1:]] for i in range(k)):
                mark.append(t)
    return tuple(mark)

def minrot(t):
    return min(t[i:]+t[:i] for i in range(len(t)))

def embeddingkey(fs):
    return min(tuple(sorted(minrot(f) for f in fs)),
               tuple(sorted(minrot(f[::-1]) for f in fs)))

def places(nb):
    n=len(nb)
    v=max(range(n),key=lambda j:nb[j].bit_count())
    u=next(i for i in range(n) if nb[v]>>i&1)
    drawn={v,u}
    states={embeddingkey(((v,u),))}
    while len(drawn)<n:
        x=max(set(range(n))-drawn,
              key=lambda a:(sum((nb[a]>>b)&1 for b in drawn), nb[a].bit_count(),-a))
        nbr=sorted(b for b in drawn if nb[x]>>b&1)
        assert nbr
        for h,b in enumerate(nbr):
            new=set()
            for fs in states:
                for j,f in enumerate(fs):
                    for i,a in enumerate(f):
                        if a!=b: continue
                        t=f[i:]+f[:i]
                        other=fs[:j]+fs[j+1:]
                        if h==0:
                            new.add(embeddingkey(other+((b,x)+t,)))
                        else:
                            for q,z in enumerate(t):
                                if z==x:
                                    new.add(embeddingkey(other+(t[:q+1],t[q:]+(b,))))
            states=new
        drawn.add(x)
    out=set()
    for fs in states:
        for i,outer in enumerate(fs):
            others=fs[:i]+fs[i+1:]
            if not all(len(f)>=3 and len(f)==len(set(f)) for f in others): continue
            c=lambda f:min(minrot(f),minrot(f[::-1]))
            out.add((c(outer),tuple(sorted(map(c,others)))))
    return sorted(out)

@lru_cache(None)
def triang(f):
    if len(f)==2: return (((),()),)
    out=[]
    for j in range(1,len(f)-1):
        split=tuple(tuple(sorted(e)) for ok,e in
                ((j>1,(f[0],f[j])),(j<len(f)-2,(f[j],f[-1]))) if ok)
        for ea,ta in triang(f[:j+1]):
            for eb,tb in triang(f[j:]):
                out.append((split+ea+eb,(tuple(sorted((f[0],f[j],f[-1]))),)+ta+tb))
    return tuple(out)

def skeletons(nb,fs):
    def go(i,nb,ts):
        if i==len(fs):
            yield nb,tuple(sorted(ts))
        else:
            for es,tri in triang(fs[i]):
                if any(nb[a]>>b&1 for a,b in es): continue
                new=list(nb)
                for a,b in es:
                    new[a]|=1<<b; new[b]|=1<<a
                yield from go(i+1,tuple(new),ts+tri)
    yield from go(0,nb,())

def masksweep(nb,ts,U):
    # Exact local filling table for an unguarded/guarded triangular cell.
    # For a guarded rainbow word, giving its center the missing color makes
    # ALL three corners pass jointly. No other center color can improve that
    # pass set. For a non-rainbow word the internal star fails for every lift.
    n=len(nb); h=len(ts)
    fm=[sum(1<<j for j in t) for t in ts]
    rainbow=[U.star(m) for m in fm]
    suffix=[U.all]*(h+1)
    for i in reversed(range(h)): suffix[i]=suffix[i+1]&rainbow[i]
    stars=[U.star(m) for m in nb]
    leaves=0; worst=None
    def dfs(i,active,hit,possible):
        nonlocal leaves,worst
        must=U.all
        for j in range(n):
            if not hit>>j&1: must &= stars[j]
        cover=possible & suffix[i] & must
        if cover:
            leaves+=1
            if worst is None or cover.bit_count()<worst[0]:
                worst=(cover.bit_count(),active,i,
                       ''.join(map(str,U.w[(cover&-cover).bit_length()-1])))
            return None
        if i==h: return active
        failed=dfs(i+1,active,hit,possible)
        if failed is not None: return failed
        return dfs(i+1,active|(1<<i),hit|fm[i],possible&rainbow[i])
    failure=dfs(0,0,0,U.all)
    return failure,leaves,worst

def get_catalog(n,U):
    if n==9:
        data=zlib.decompress(base64.b85decode("c-nIm$;)Eo@p=7$Q3pf_ikzOsDmbZU4Qn9JSw40l!6Wn7RgN}&;4)P7jOKRPz*fqwG{fU34*(V664("))
        gs=[]
        for i in range(0,len(data),5):
            k=int.from_bytes(data[i:i+5],"little")
            g=nx.empty_graph(n)
            g.add_edges_from(e for h,e in enumerate(combinations(range(n),2)) if k>>h&1)
            gs.append(g)
        return gs
    gs=[]
    atlas=[g for g in nx.graph_atlas_g() if len(g)==7 and nx.is_connected(g)
           and nx.check_planarity(g)[0]]
    def add(g):
        if not any(nx.is_isomorphic(g,h) for h in gs):
            gs.append(g.copy())
    for g in atlas:
        nb=adj(g)
        if n==7:
            if markings(nb,U): add(g)
        else:
            # Every connected order-eight graph has a non-cut vertex.
            for mask in range(1,1<<7):
                m=tuple(b|(((mask>>i)&1)<<7) for i,b in enumerate(nb))+(mask,)
                if not markings(m,U): continue
                G=g.copy()
                G.add_edges_from((7,i) for i in range(7) if mask>>i&1)
                if nx.check_planarity(G)[0]: add(G)
    return gs

for n in (7,8,9):
    U=Colors(n)
    gs=get_catalog(n,U)
    summary=Counter(); dist=Counter(); lookup={}; hardest=None
    print("order",n,"catalog size",len(gs),"by minimum degree",
          sorted(Counter(min(dict(g.degree()).values()) for g in gs).items()),flush=True)
    for g in gs:
        nb=adj(g); marks=markings(nb,U)
        assert marks
        summary['markings']+=len(marks)
        for outer,fs in places(nb):
            summary['placements']+=1
            for key in skeletons(nb,fs):
                final,ts=key
                summary['legal polygon fillings']+=1
                summary['one-level guarded specifications (placement multiplicity)']+=1<<len(ts)
                if key not in lookup:
                    failure,leaves,worst=masksweep(final,ts,U)
                    if failure is not None:
                        triangles=[ts[i] for i in range(len(ts)) if failure>>i&1]
                        print("CANDIDATE outer",outer,"bounded triangles",ts,"guard these",triangles,flush=True)
                        # Independent one-hot SAT, unrestricted incl. improper maps.
                        from pysat.solvers import Solver
                        from itertools import combinations as C
                        G=nx.empty_graph(n)
                        G.add_edges_from((a,b) for a,b in C(range(n),2) if final[a]>>b&1)
                        for j,t in enumerate(triangles,n): G.add_edges_from((j,x) for x in t)
                        with Solver(name='g3') as S:
                            X=lambda v,c:4*v+c+1
                            for v in G:
                                S.add_clause([X(v,c) for c in range(4)])
                                for a,b in C(range(4),2): S.add_clause([-X(v,a),-X(v,b)])
                                d=min(3,len(G[v]))
                                for avoided in C(range(4),d-1):
                                    S.add_clause([X(u,c) for u in G[v] for c in range(4) if c not in avoided])
                            print("independent unrestricted satisfiable?",S.solve(),flush=True)
                        raise SystemExit
                    lookup[key]=leaves
                    dist[leaves]+=1
                    if hardest is None or leaves>hardest[0]:
                        hardest=(leaves,outer,ts,worst)
    summary['distinct labeled skeleton/face keys']=len(lookup)
    print("counts",dict(summary),"one uniform word",dist[1],
          "max subcubes needed and example (leaf witness, active mask, depth, word)",hardest,
          "elapsed",round(time.monotonic()-clock,2),flush=True)
```

