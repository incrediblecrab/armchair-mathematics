```python
# r=3/2. Use the graph of ALL accepting pairs on the m rejecting
# singleton coordinates, not only the positive-weight pairs. This does
# not change its degree or matching bounds and weakens the projection
# bound only in the safe direction: m <= 3h+e.
#
# New radius-three obstruction. For a nonedge uv and each vertex
# z in N(u) union N(v), the triple uvz extends an accepting pair.
# At most three such triples can accept, by the menu at rejecting uv.
# Charge each rejecting triple so demanded to one of its accepting
# pairs. Each accepting pair has at most one rejecting extension; each
# such triple can pay for at most two nonedges. Consequently
# sum_{uv nonedge} max(0, |N(u) union N(v)|-3) <= 2e.
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import networkx as nx

def compkey(H):
    n=len(H)
    br=[v for v,d in H.degree if d==3]
    if not br:
        return (0,n,H.number_of_edges())
    # Canonical multigraph of branch-to-branch chains and pendant chains.
    # Loops are traversed twice, as are ordinary branch-to-branch chains.
    A=[]
    for u in br:
        for v in H[u]:
            prev,cur,k=u,v,1
            while H.degree(cur)==2:
                z=next(w for w in H[cur] if w!=prev)
                prev,cur,k=cur,z,k+1
            A.append((u,cur,k))
    def code(order):
        idx={v:i for i,v in enumerate(order)}
        return tuple(sorted((idx[u],idx.get(v,-1),k) for u,v,k in A))
    return (len(br),min(code(order) for order in permutations(br)))

def graphkey(G):
    return tuple(sorted(compkey(G.subgraph(S)) for S in nx.connected_components(G)
                        if len(S)>1))

def cores(N,numax,emin):
    kinds=[(k,cycle) for k in range(2,2*numax+2)
           for cycle in (False,True) if k>=3 or not cycle]
    def rec(start,left,order,parts,e):
        if e>=emin:
            G=nx.empty_graph(N)
            off=0
            for k,cy in parts:
                G.add_edges_from((off+j,off+j+1) for j in range(k-1))
                if cy: G.add_edge(off+k-1,off)
                off+=k
            yield G
        for a in range(start,len(kinds)):
            k,cy=kinds[a]
            if k//2<=left and order+k<=N:
                yield from rec(a,left-k//2,order+k,parts+[(k,cy)],e+k-1+int(cy))
    yield from rec(0,numax,0,[],0)

def frac_twice(G):
    # Bipartite double cover, with an explicitly checked vertex cover.
    N=len(G)
    H=nx.empty_graph(2*N)
    for i,j in G.edges:
        H.add_edges_from(((i,N+j),(j,N+i)))
    L=set(range(N))
    M=nx.bipartite.maximum_matching(H,top_nodes=L)
    C=nx.bipartite.to_vertex_cover(H,M,top_nodes=L)
    assert all(i in C or j in C for i,j in H.edges)
    return len(C)

def examine(h):
    # h=0: extremality gives e_support+t<=m<=e_support, no triples.
    # h=3: 2e<=9, m<=9+e, E<=e, so 3(W-3)<=9+2e<=17.
    nu=6-h
    # h=1: delete at most 3 edges to reach max degree 2, where e<=3nu.
    # h=2: delete at most 6 edges to reach a matching, hence e<=nu+6.
    # In BOTH cases at most 3 degree-three vertices, since each costs
    # 1 (h=1) or 2 (h=2) from the deficiency budget 3h.
    emax=3*nu+3 if h==1 else nu+6
    N=emax+3*h
    # 3(W-h)<=m+E<=3h+e+1.5nu.
    emin=(6*(9-h)-6*h-3*nu)//2+1
    layer={graphkey(G):G for G in cores(N,nu,emin-3)}
    counts=Counter()
    left=[]
    for depth in range(4):
        nxt={}
        seen=set()
        for G in layer.values():
            deg=dict(G.degree())
            e=G.number_of_edges()
            if e>=emin and sum(d>0 for d in deg.values())<=3*h+e:
                b=frac_twice(G)
                if 2*(3*h+e)+b>6*(9-h):
                    counts['mass_candidates']+=1
                    need=sum(max(0,len(set(G[u])|set(G[v]))-3)
                             for u,v in combinations(G,2) if not G.has_edge(u,v))
                    if need<=2*e:
                        counts['radius3_survivors']+=1
                        left.append((e,b,need,graphkey(G)))
            if depth==3 or e>=emax: continue
            # Any graph with a degree-three vertex can delete an edge
            # at that vertex and recurse. Restore only such edges: each
            # restoration creates at least one new branch.
            nonisol=[v for v,d in deg.items() if d]
            iso=next((v for v,d in deg.items() if not d),None)
            pool=nonisol+([] if iso is None else [iso])
            for i,j in combinations(pool,2):
                if max(deg[i],deg[j])!=2 or G.has_edge(i,j): continue
                ds=[d+(v==i or v==j) for v,d in deg.items()]
                if sum(d==3 for d in ds)>3 or sum(max(0,d-(3-h)) for d in ds)>3*h: continue
                G.add_edge(i,j)
                key=graphkey(G)
                if key not in seen:
                    seen.add(key)
                    if len(nx.max_weight_matching(G,maxcardinality=True))<=nu:
                        nxt[key]=G.copy()
                G.remove_edge(i,j)
        layer=nxt
    print("h, edge range, counts:",h,(emin,emax),dict(counts))
    uniques=set(left)
    print("unique radius-three survivors:",len(uniques))
    for row in sorted(uniques)[:20]: print(row)

examine(1)
examine(2)
```
