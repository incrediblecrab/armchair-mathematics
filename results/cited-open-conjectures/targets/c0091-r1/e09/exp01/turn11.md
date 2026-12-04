```python
import itertools as I, collections as C, time
import numpy as np
import networkx as nx

t0=time.monotonic()
E=list(I.permutations(range(4),2)); P=list(I.permutations(range(4)))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],np.int32)
rev=np.array([E.index((b,a)) for a,b in E])
norm=np.array([next(d for d in D if d[i]==0) for i in range(12)])
sw=D[P.index((0,1,3,2))]
tri=np.array(list(I.product(range(12),repeat=3)),np.int32)
wt=np.array([144,12,1]); act=D[:,tri]@wt
rep=np.unique(act.min(axis=0)); n=len(rep)
orb=np.searchsorted(rep,act.min(axis=0)); mult=np.bincount(orb)
flip=rev[tri]@wt
W=list(I.permutations(range(3)))
wire=np.array([tri[:,p]@wt for p in W])
pw=12**np.arange(4,-1,-1,dtype=np.int32)

# A vertex can carry two half-edges. Put these on opposite shores so every
# individual three-wire seam still has three distinct ports on each side.
def table(g,H):
    N=dict(g.adjacency())
    # Choose the port order once; external colours can be chosen independently
    # at distinct vertices, but NOT at two half-edges on the same vertex.
    idx={v:[i for i in range(6) if H[i]==v] for v in g}
    inside=[v for v in g if not idx[v]]
    o=sorted(g,key=lambda v:(-g.degree(v),v))
    c={};sig=set()
    def dfs(i,k):
        if i==len(o):
            if any(len({c[w] for w in N[v]})!=2 for v in inside):return
            data=[]
            for v in g:
                if idx[v]:
                    a=tuple(sorted({c[w] for w in N[v]}))
                    data.append((tuple(idx[v]),c[v],a))
            sig.add(tuple(data));return
        v=o[i]
        for x in range(min(k+1,4)):
            if any(c.get(w)==x for w in N[v]):continue
            c[v]=x;dfs(i+1,max(k,x+1));del c[v]
    dfs(0,0)
    tab=np.zeros(12**5,bool)
    for s in sig:
        opts=[]; order=[]
        for inds,x,a in s:
            order.extend(inds)
            opts.append([tuple(E.index((x,y)) for y in z)
                         for z in I.product(set(range(4))-{x},repeat=len(inds))
                         if len(set(a).union(z))==2])
        rows=np.array([sum(q,()) for q in I.product(*opts)],np.int32)
        if not len(rows):continue
        rows=rows[:,np.argsort(order)]
        u=norm[rows[:,0,None],rows][:,1:]
        tab[u@pw]=1;tab[sw[u]@pw]=1
    tab=tab.reshape((12,)*5);z=np.empty((12,)*6,bool)
    for i,p in enumerate(norm):z[i]=tab[np.ix_(p,p,p,p,p)]
    return z

tiles=[]
def add(g):
    g=nx.convert_node_labels_to_integers(g,ordering="sorted")
    if nx.is_connected(g) and all(1<=d<=3 for _,d in g.degree()) and sum(3-d for _,d in g.degree())==6:
        if not any(len(t)==len(g) and nx.is_isomorphic(t,g) for t in tiles):tiles.append(g)
for g in nx.graph_atlas_g():
    if len(g) in (4,6):add(g)
# Add one triangle expansion at any saturated vertex of an atlas tile.
for g in tiles.copy():
    for v in g:
        if g.degree(v)!=3:continue
        a,b,c=sorted(g[v]); t=g.copy();t.remove_edges_from([(v,b),(v,c)])
        x=len(g);y=x+1;t.add_edges_from([(v,x),(x,y),(y,v),(x,b),(y,c)]);add(t)

records=[]; seen=set()
for k,g in enumerate(tiles):
    H=tuple(v for v in sorted(g) for _ in range(3-g.degree(v)))
    z=table(g,H)
    for l in I.combinations(range(6),3):
        r=tuple(a for a in range(6) if a not in l)
        L=tuple(H[a] for a in l);R=tuple(H[a] for a in r)
        if min(len(set(L)),len(set(R)))<3:continue
        A=z.transpose(l+r).reshape(1728,1728)[flip]
        # Quotient simultaneous graph symmetries only if port overlap is
        # preserved as well; two-block closures can otherwise differ in validity.
        overlap=tuple((a,b) for a,b in I.product(range(3),repeat=2) if L[a]==R[b])
        key=(np.packbits(A[rep]).tobytes(),overlap)
        if key in seen:continue
        seen.add(key)
        records.append((k,L,R,A[rep].copy(),np.packbits(A,axis=1,bitorder="little")))
print("connected six-half-edge tiles",len(tiles),"split records",len(records),
      "orders",dict(C.Counter(map(len,tiles))),flush=True)
# All wirings between a pair: for the first seam match right wire a to left
# wire p[a]. The second seam uses q[b] in the same convention.
def makegraph(letters,perms):
    G=nx.Graph(); sizes=[len(tiles[records[a][0]]) for a in letters]
    off=np.cumsum([0]+sizes[:-1]).tolist()
    for i,a in enumerate(letters):
        k=records[a][0]; G.add_nodes_from(off[i]+v for v in tiles[k])
        G.add_edges_from((off[i]+v,off[i]+w) for v,w in tiles[k].edges())
    for i,a in enumerate(letters):
        j=(i+1)%len(letters); L=records[letters[j]][1];R=records[a][2]
        for w in range(3):
            u,v=off[i]+R[w],off[j]+L[perms[i][w]]
            if u==v or G.has_edge(u,v):return None
            G.add_edge(u,v)
    assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
    return G
def free(g):
    order=list(g);N={v:tuple(sorted(g[v])) for v in g}
    nodes=0
    def search(c,edges,pending):
        nonlocal nodes
        nodes+=1
        if not pending:return c
        best=None
        for v in pending:
            opts=[]
            for k in range(3):
                x,y=sorted((c[N[v][(k+1)%3]],c[N[v][(k+2)%3]]));z=c[N[v][k]]
                if z not in (x,y) and (x,y) not in edges:opts.append((x,y,z))
            if best is None or len(opts)<len(best[1]):best=v,opts
            if not opts:break
        v,opts=best
        for x,y,z in opts:
            f=lambda a:x if a==y else a
            ed={tuple(sorted((f(a),f(b)))) for a,b in edges}|{tuple(sorted((x,z)))}
            ans=search(tuple(map(f,c)),ed,pending-{v})
            if ans is not None:return ans
        return None
    return search(tuple(range(len(g))),{tuple(sorted(e)) for e in g.edges()},set(g)),nodes

# Instead of forming one product per seam permutation, intersect the actual
# two directed transition tables transposed. Normalize the seam on the fixed
# side only; do not identify two independently permuted colour palettes.
rng=np.random.default_rng(411)
rare=[]; counts=C.Counter(); fails={}; bad=0
K=len(records)
# Prioritize sparse products and include both tree shapes. Bound the number
# of split pairs, not the number of placements of a sampled pair.
rank=sorted(range(K),key=lambda j:int(records[j][3].sum(axis=1)@mult))
take=sorted(set(rank[:36])|set(map(int,rng.choice(K,min(18,K),replace=False))))
letters={i:int.from_bytes(np.packbits(records[i][3],bitorder="little").tobytes(),"little") for i in take}
for j in take:
    B=np.unpackbits(records[j][4],axis=1,bitorder="little").view(bool)
    for pi,p in enumerate(W):
        # Left order required by tile j: state t -> t[inverse(p)].
        mid=wire[W.index(tuple(np.argsort(p)))]
        for qi,q in enumerate(W):
            # For tile j to output root state s after reordering by q, its
            # original output must have wire b equal to s[q[b]].
            back=int.from_bytes(np.packbits(B[np.ix_(mid,wire[qi,rep])].T,
                                            bitorder="little").tobytes(),"little")
            for i in take:
                counts["tests"]+=1
                witness=letters[i]&back
                if witness:
                    if (i+j+pi+qi)%37==0:
                        rare.append((witness.bit_count(),i,j,pi,qi))
                    continue
                G=makegraph((i,j),(p,q))
                if G is None:counts["invalid empty"]+=1;continue
                counts["valid empty"]+=1
                key=(len(G),nx.weisfeiler_lehman_graph_hash(G,iterations=4))
                bucket=fails.setdefault(key,[])
                if any(nx.is_isomorphic(G,F) for F in bucket):continue
                bucket.append(G)
                c,t=free(G)
                if c is not None:
                    assert all(c[u]!=c[v] for u,v in G.edges()) and all(len({c[w] for w in G[v]})==2 for v in G)
                    bad+=1
                print("distinct four failure",len(G),"word",(i,j,pi,qi),
                      "graph6",nx.to_graph6_bytes(G,header=False).strip().decode(),
                      "unrestricted",c,"branch nodes",t,flush=True)
print("selected split records",len(take),"pair census",dict(counts),
      "distinct simple four failures",sum(map(len,fails.values())),"candidates",bad,flush=True)
print("small overlaps for longer walks",sorted(rare)[:8])
print("elapsed",round(time.monotonic()-t0,2))
```
