```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

def ed(u,v): return (min(u,v),max(u,v))

def root(a,b):
    Q=nx.petersen_graph()
    L=nx.line_graph(Q)
    D=nx.single_source_shortest_path_length(L,next(e for e in L if ed(*e)==(0,1)))
    G=nx.empty_graph(44); off=0; ports=[]
    for t in (a,0,b,0,0):
        H=Q.copy()
        if t:
            left=(0,1); right=min(ed(*e) for e in L if D[e]==t)
            H.remove_edges_from([left,right])
        else:
            left=sorted(set(Q[0])-{1}); right=sorted(set(Q[1])-{0})
            H.remove_nodes_from([0,1])
        pos={v:off+i for i,v in enumerate(sorted(H))}; off+=len(H)
        G.add_edges_from((pos[u],pos[v]) for u,v in H.edges())
        ports.append(([pos[v] for v in left],[pos[v] for v in right]))
    for i,(_,r) in enumerate(ports): G.add_edges_from(zip(r,ports[(i+1)%5][0]))
    return G

graphs=[root(2,2),root(2,3),root(3,3)]
for par,a,b,x,y in [
    (1,1,2,28,38),(1,1,6,36,37),(1,2,7,38,28),(1,3,4,38,28),(1,3,8,38,28),
    (2,1,2,28,38),(2,1,6,36,37),(2,2,7,38,28),(2,3,4,38,28),(2,3,8,38,28),
    (2,10,18,28,38),(2,18,22,28,38),(3,2,3,28,38),(3,3,12,28,38),
    (4,1,6,36,41),(4,1,28,13,3),(9,1,6,36,41),(9,1,28,13,3)]:
    G=graphs[par-1].copy()
    G.remove_edge(a,b); G.remove_edge(x,y); G.add_edges_from([(a,x),(b,y)])
    graphs.append(G)
for par,a,b,c,d,e,f in [
    (1,2,1,28,29,39,32),(1,2,1,28,33,39,32),(2,2,1,28,29,39,32),
    (4,36,0,20,19,39,32),(4,2,38,10,18,39,32),(4,2,38,18,22,39,32),
    (4,2,38,18,23,39,32),(4,2,38,19,24,39,32),(9,2,38,10,18,39,32),
    (10,2,1,28,29,39,32)]:
    G=graphs[par-1].copy()
    G.remove_edge(a,b); G.remove_edge(c,d); G.remove_edge(e,f)
    G.add_edges_from([(b,c),(d,e),(f,a)])
    graphs.append(G)

def structure(G):
    assert set(G)==set(range(44)) and nx.is_connected(G)
    assert all(d==3 for _,d in G.degree()) and nx.number_of_selfloops(G)==0
    E=sorted(ed(*e) for e in G.edges())
    girth=44
    for u,v in E:
        G.remove_edge(u,v)
        girth=min(girth,1+nx.shortest_path_length(G,u,v))
        G.add_edge(u,v)
    # A set of edges is a cut iff its parity column sum in a cycle basis is zero.
    cols={e:0 for e in E}
    for i,cy in enumerate(nx.cycle_basis(G)):
        for j,u in enumerate(cy): cols[ed(u,cy[j-1])]|=1<<i
    vs=list(cols.values())
    assert len(set(vs))==66 and 0 not in vs
    inv={v:i for i,v in enumerate(vs)}
    pairs=defaultdict(list)
    stars={frozenset(E.index(ed(u,v)) for v in G[u]) for u in G}
    cuts3=set()
    for i,j in combinations(range(66),2):
        s=vs[i]^vs[j]
        if s in inv: cuts3.add(frozenset((i,j,inv[s])))
        pairs[s].append((i,j))
    assert cuts3==stars
    cuts4={frozenset(p+q) for bucket in pairs.values() for p,q in combinations(bucket,2)}
    trivial4={frozenset(E.index(ed(w,z)) for w in (u,v) for z in G[w] if z not in (u,v))
              for u,v in E}
    assert trivial4<=cuts4 and cuts4-trivial4
    return girth,len(cuts4-trivial4)

def factor_scan(G):
    adj=[sorted(G[u]) for u in range(44)]
    masks=[sum(1<<v for v in row) for row in adj]
    hist=Counter(); mate=[-1]*44; selected=None
    def rec(rem):
        nonlocal selected
        if rem:
            b=rem&-rem; u=b.bit_length()-1; poss=masks[u]&rem
            while poss:
                t=poss&-poss; poss-=t; v=t.bit_length()-1
                mate[u]=v; mate[v]=u; rec(rem^b^t)
            return
        cs=[]; seen=set()
        for u in range(44):
            if u in seen: continue
            c=[]; p=mate[u]; w=u
            while w not in seen:
                seen.add(w); c.append(w)
                p,w=w,next(x for x in adj[w] if x!=mate[w] and x!=p)
            assert w==u
            cs.append([ed(x,c[(i+1)%len(c)]) for i,x in enumerate(c)])
        k=sum(len(c)%2 for c in cs)
        hist[k]+=1
        if k==4 and selected is None: selected=(set(ed(u,v) for u,v in enumerate(mate)),cs)
    rec((1<<44)-1)
    assert min(hist)==4 and selected is not None
    return hist,selected

def verify(G,col):
    assert set(col)=={ed(*e) for e in G.edges()} and set(col.values())<=set(range(6))
    for k in range(6):
        F={e for e,c in col.items() if c==k}
        U={v for e in F for v in e}
        assert len(U)==2*len(F)
        assert k<2 or {ed(*e) for e in G.subgraph(U).edges()}==F

def conflicts(G):
    L=nx.line_graph(G)
    d={}
    for e,ds in nx.all_pairs_shortest_path_length(L,cutoff=2):
        for f,n in ds.items():
            a,b=ed(*e),ed(*f)
            if a<b: d[a,b]=n
    return d

def patterns(G,P,cs,D):
    E=sorted(ed(*e) for e in G.edges()); idx={e:i for i,e in enumerate(E)}
    odd=[c for c in cs if len(c)%2]; total=1
    for c in odd: total*=len(c)
    assert total>=64
    def var(e,k): return 1+4*idx[e]+k
    def gate(e): return 265+idx[e]
    successes=0; first=None
    with Solver(name='g3') as s:
        for e in E:
            row=[var(e,k) for k in range(4)]
            s.add_clause([-gate(e)]+row)
            for x,y in combinations(row,2): s.add_clause([-x,-y])
        for e,f in sorted(D):
            for k in range(4): s.add_clause([-var(e,k),-var(f,k)])
        for j in range(64):
            r=j*(total-1)//63; B=set()
            for c in reversed(odd):
                r,i=divmod(r,len(c)); B.add(c[i])
            R=P|B
            if not s.solve(assumptions=[gate(e) for e in sorted(R)]): continue
            m=set(s.get_model())
            col={e:2+next(k for k in range(4) if var(e,k) in m) for e in R}
            for c in cs:
                if len(c)%2:
                    i=next(i for i,e in enumerate(c) if e in B)
                    c=c[i+1:]+c[:i]
                col.update({e:i%2 for i,e in enumerate(c)})
            verify(G,col); successes+=1
            if first is None: first=j+1
    return successes,first

allhist=Counter(); profiles=defaultdict(list); structure_hist=Counter()
success=[]; firsts=[]; Ds=[]; Es=[]
for i,G in enumerate(graphs):
    structure_hist[structure(G)]+=1
    h,(P,cs)=factor_scan(G); allhist.update(h)
    key=(tuple(sorted(h.items())),
         tuple(sorted(tuple(sorted(Counter(d.values()).items()))
                      for _,d in nx.all_pairs_shortest_path_length(G))))
    assert not any(nx.is_isomorphic(G,F) for F in profiles[key])
    profiles[key].append(G)
    D=conflicts(G); Ds.append(D); Es.append({ed(*e) for e in G.edges()})
    n,t=patterns(G,P,cs,D); success.append(n); firsts.append(t)
print("independently verified isotypes:",len(graphs),"factor histogram:",dict(allhist))
print("(girth, number of cyclic 4-cuts) histogram:",dict(sorted(structure_hist.items())))
print("SAT counts out of 64 in ID order:",success,"first SAT trial histogram:",dict(Counter(firsts)),flush=True)

# Compress the positive certificates. An edge occurring in several graphs may
# share its color across them, but impose conflicts only where a graph has them.
fixed=sorted(set.intersection(*Es)); opt=sorted(set.union(*Es)-set(fixed)); U=fixed+opt
idx={e:i for i,e in enumerate(U)}
masks=[sum(1<<i for i,e in enumerate(opt) if e in S) for S in Es]
assert len(set(masks))==31
print("fixed edges:",' '.join(f'{u}-{v}' for u,v in fixed))
print("optional edges (bit 0 first):",' '.join(f'{u}-{v}' for u,v in opt))
print("optional masks in ID order (hex):",' '.join(f'{m:x}' for m in masks),flush=True)
def compress(ids):
    d={}
    for j in ids:
        for p,n in Ds[j].items(): d[p]=min(d.get(p,3),n)
    def var(e,k): return 1+6*idx[e]+k
    with Solver(name='g3') as s:
        for e in U:
            row=[var(e,k) for k in range(6)]
            s.add_clause(row)
            for x,y in combinations(row,2): s.add_clause([-x,-y])
        for (e,f),n in sorted(d.items()):
            for k in range(0 if n==1 else 2,6): s.add_clause([-var(e,k),-var(f,k)])
        if len(ids)>1:
            s.conf_budget(30000)
            sat=s.solve_limited()
        else: sat=s.solve()
        if sat:
            m=set(s.get_model())
            col={e:next(k for k in range(6) if var(e,k) in m) for e in U}
            for j in ids: verify(graphs[j],{e:col[e] for e in Es[j]})
            print("shared witness IDs",ids[0]+1,"through",ids[-1]+1,
                  "fixed",''.join(str(col[e]) for e in fixed),
                  "optional",''.join(str(col[e]) for e in opt),flush=True)
            return
    assert len(ids)>1, "unrestricted single graph needs an UNSAT proof"
    k=len(ids)//2; compress(ids[:k]); compress(ids[k:])
compress(list(range(31)))
```
