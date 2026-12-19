```python
from collections import Counter, defaultdict, deque
from itertools import combinations
from random import Random
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

rows=(2054,261,4099,2068,3080,4672,657,5216,2120,2096,392,776,1186)
labels=(3,11,6,7,12)
ports=tuple(v for v in range(13) if v not in labels)
V=range(15)
deg=[(3,4),(3,5),(4,3),(4,3),(4,3)]*2+[(4,3),(5,3),(3,4),(3,4),(3,4)]
A={v for v in V if deg[v][0]==3}
B=set(V)-A
fixed=set()
tagged={}
for c in range(3):
    def node(v):
        return 5*c+labels.index(v) if v in labels else 15+ports.index(v)
    for x,row in enumerate(rows):
        for y in range(13):
            if not (row>>y)&1: continue
            u,v=(x,y) if c<2 else (y,x)
            a,b=node(u),node(v)
            if a<15 and b<15: fixed.add((a,b))
            else: tagged[c,u,v]=(a,b)
starts=[e for e,(u,v) in tagged.items() if u<15]
ends=[e for e,(u,v) in tagged.items() if v<15]
inner=[e for e,(u,v) in tagged.items() if min(u,v)>=15]
assert (len(fixed),len(starts),len(ends),len(inner))==(18,36,36,36)
for p in range(15,23):
    assert sum(u==p for u,v in tagged.values())==sum(v==p for u,v in tagged.values())

cuts=[s for k in range(3) for s in combinations(V,k)]
live=[sum(1<<j for j,s in enumerate(cuts) if v not in s) for v in V]
root=[sum(1<<j for j,s in enumerate(cuts) if next(i for i in V if i not in s)==v) for v in V]
def reach(E,initial):
    a=initial.copy()
    while True:
        old=a.copy()
        for u,v in E: a[v]|=a[u]&live[v]
        if a==old: return a

def experiment(crossonly,q):
    rng=Random(1700+20*crossonly+q)
    pool=IDPool()
    sol=Solver(name="g4")
    def eq(L,k):
        if not 0<=k<=len(L): sol.add_clause([]); return
        if not L: return
        if k==0 or k==len(L):
            for v in L: sol.add_clause([v if k else -v])
        else:
            sol.append_formula(CardEnc.equals(L,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def amo(L):
        if len(L)>1:
            sol.append_formula(CardEnc.atmost(L,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    X={(u,v):pool.id(('output',u,v)) for u in V for v in V
       if u!=v and (u,v) not in fixed and (not crossonly or u//5!=v//5)}
    if not crossonly:
        # Count only the extra outputs made possible by permitting same-copy arcs.
        sol.add_clause([var for (u,v),var in X.items() if u//5==v//5])
    for i in V:
        eq([var for (u,v),var in X.items() if u==i],deg[i][0]-sum(u==i for u,v in fixed))
        eq([var for (u,v),var in X.items() if v==i],deg[i][1]-sum(v==i for u,v in fixed))
    low={(u,v):var for (u,v),var in X.items() if u in A and v in B}
    eq(list(low.values()),q)
    for s in combinations(V,2):
        sol.add_clause([var for (u,v),var in low.items() if u not in s and v not in s])

    # Each commodity is a tagged survivor source. Every actual boundary
    # arc is used; an internal tagged arc has capacity one across all sources.
    F={(i,e):pool.id(('use',i,e)) for i in V for e in inner+ends
       if e in inner or (i,tagged[e][1]) in X}
    for e in inner: amo([F[i,e] for i in V])
    for e in ends: eq([F[i,e] for i in V if (i,e) in F],1)
    for (i,j),var in X.items():
        L=[F[i,e] for e in ends if tagged[e][1]==j]
        amo(L)
        sol.add_clause([-var]+L)
        for t in L: sol.add_clause([-t,var])
    for i in V:
        for p in range(15,23):
            supply=sum(tagged[e]==(i,p) for e in starts)
            inc=[F[i,e] for e in inner if tagged[e][1]==p]
            out=[F[i,e] for e in inner+ends if (i,e) in F and tagged[e][0]==p]
            eq(inc+[-t for t in out],len(out)-supply)

    def verify_routes(model,E):
        used=set(); pairs=[]
        for i in V:
            rem={e for e in starts if tagged[e][0]==i}
            rem.update(e for e in inner+ends if (i,e) in F and F[i,e] in model)
            while any(tagged[e][0]==i for e in rem):
                pred={i:None}; todo=deque([i]); end=None
                while todo and end is None:
                    u=todo.popleft()
                    for e in rem:
                        a,b=tagged[e]
                        if a!=u or b in pred: continue
                        pred[b]=(a,e)
                        if b<15: end=b; break
                        todo.append(b)
                assert end is not None
                pairs.append((i,end)); v=end
                while v!=i:
                    v,e=pred[v]
                    assert e not in used
                    rem.remove(e); used.add(e)
        assert len(pairs)==len(set(pairs))==36 and set(pairs)==E-fixed
        unused=set(tagged)-used
        assert unused<=set(inner)
        assert all(sum(tagged[e][0]==p for e in unused)==sum(tagged[e][1]==p for e in unused)
                   for p in range(15,23))

    stats=Counter(); hist=Counter(); seen=set(); best=None; t0=monotonic()
    keys=list(X); attempts=0
    while stats['strong']<32 and attempts<320 and monotonic()-t0<57:
        attempts+=1
        sol.set_phases([var if rng.randrange(4)==0 else -var for var in X.values()])
        pins=[X[e] for e in rng.sample(keys,3)] if attempts%5 else []
        sol.conf_budget(18000)
        ans=sol.solve_limited(assumptions=pins)
        if ans is not True:
            stats['budget' if ans is None else 'unsat pins' if pins else 'exhausted']+=1
            if ans is False and not pins: break
            continue
        model=set(sol.get_model())
        E=fixed|{e for e,var in X.items() if var in model}
        row=tuple(sum(1<<v for x,v in E if x==u) for u in V)
        assert row not in seen; seen.add(row)
        assert len(E)==54 and all((sum(x==i for x,y in E),sum(y==i for x,y in E))==deg[i] for i in V)
        verify_routes(model,E)
        # Block the output, not the flow; its number of arcs is fixed.
        sol.add_clause([-X[e] for e in E-fixed])
        H=sorted((u,v) for u,v in E if u in B and v in A)
        assert len(H)==q+9
        g=nx.Graph(); g.add_edges_from(H)
        cycles=nx.cycle_basis(g)
        for C in cycles:
            cyc=zip(C,C[1:]+C[:1])
            sol.add_clause([-X[u,v] if (u,v) in H else -X[v,u] for u,v in cyc])
        forward=reach(E,root); backward=reach([(v,u) for u,v in E],root)
        strong=forward==backward==live
        if cycles: stats['cyclic forest rejected']+=1; continue
        if not strong: stats['forest not strong']+=1; continue
        stats['strong']+=1
        witnesses=[]; removable=[]
        for u,v in H:
            start=[0]*15; start[u]=live[u]
            bad=live[u]&live[v]&~reach(E-{(u,v)},start)[v]
            if bad: witnesses.append((u,v,cuts[(bad&-bad).bit_length()-1]))
            else: removable.append((u,v))
        h=len(witnesses); hist[h]+=1
        if best is None or h>best[0]:
            bypass=None
            if removable:
                u,v=removable[0]
                G=nx.DiGraph(); G.add_edges_from(E-{(u,v)})
                paths=list(nx.node_disjoint_paths(G,u,v))[:3]
                assert len(paths)==3 and len(set(z for P in paths for z in P[1:-1]))==sum(len(P)-2 for P in paths)
                bypass=(u,v,paths)
            best=(h,row,witnesses,bypass)
    sol.delete()
    print("cross-only" if crossonly else "pooled with at least one same-copy residual arc",
          "q,h",q,q+9,"distinct routed outputs",len(seen),"counts",dict(stats),
          "critical-heavy histogram among strong forests",dict(sorted(hist.items())),
          "best (critical count, rows, cuts, removable-arc bypasses)",best,flush=True)

for crossonly in (True,False):
    for q in (3,4): experiment(crossonly,q)
```
