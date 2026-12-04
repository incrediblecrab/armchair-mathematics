```python
import itertools as I, collections as C, time, warnings
import networkx as nx
import numpy as np

start=time.monotonic()
warnings.filterwarnings("ignore",category=UserWarning,module="networkx")
E=list(I.permutations(range(4),2)); P=list(I.permutations(range(4)))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],np.int32)
rev=np.array([E.index((b,a)) for a,b in E])
norm=np.array([next(d for d in D if d[i]==0) for i in range(12)])
sw=D[P.index((0,1,3,2))]
tri=np.array(list(I.product(range(12),repeat=3)),np.int32)
wt=np.array([144,12,1]); act=D[:,tri]@wt
rep=np.unique(act.min(axis=0)); n=len(rep)
flip=rev[tri]@wt; W=list(I.permutations(range(3)))
inv=[W.index(tuple(np.argsort(p))) for p in W]
wire=np.array([tri[:,p]@wt for p in W])
assert all(np.array_equal(wire[t,wire[inv[t]]],np.arange(1728)) for t in range(6))
pw=12**np.arange(4,-1,-1,dtype=np.int32)

def valid(g,c):
    return (len(c)==len(g) and all(c[u]!=c[v] for u,v in g.edges())
            and all(len({c[w] for w in g[v]})==2 for v in g))
def exact(g,four=False):
    N=[tuple(sorted(g[v])) for v in range(len(g))]
    levels=[0]*(len(g)+1);quotnodes=0
    def visit(c,ed,pending):
        nonlocal quotnodes
        levels[len(g)-len(pending)]+=1
        if not pending:
            if not four:return c
            Q={v:set() for v in c}
            for a,b in ed:Q[a].add(b);Q[b].add(a)
            col={}
            def ds(k):
                nonlocal quotnodes
                quotnodes+=1
                if len(col)==len(Q):return tuple(col[v] for v in c)
                u=max(Q.keys()-col.keys(),key=lambda v:(len({col[w] for w in Q[v] if w in col}),len(Q[v]),-v))
                for x in range(min(4,k+1)):
                    if any(col.get(v)==x for v in Q[u]):continue
                    col[u]=x;r=ds(max(k,x+1))
                    if r is not None:return r
                    del col[u]
                return None
            return ds(0)
        best=None
        for v in pending:
            a=N[v];opts=[]
            for j in range(3):
                x,y=sorted((c[a[(j+1)%3]],c[a[(j+2)%3]]));z=c[a[j]]
                if z not in (x,y) and (x,y) not in ed:opts.append((x,y,z))
            if best is None or len(opts)<len(best[1]):best=v,opts
            if not opts:break
        v,opts=best
        for x,y,z in opts:
            f=lambda a:x if a==y else a
            ed2={tuple(sorted((f(a),f(b)))) for a,b in ed}|{tuple(sorted((x,z)))}
            r=visit(tuple(map(f,c)),ed2,pending-{v})
            if r is not None:return r
        return None
    r=visit(tuple(range(len(g))),{tuple(sorted(e)) for e in g.edges()},set(g))
    if r is not None:assert valid(g,r) and (not four or len(set(r))<=4)
    return r,levels,quotnodes

old=nx.from_graph6_bytes(b"Mhd?_OC?wC?`_PGI?")
c,_,_=exact(old,True)
print("independent four-colouring of previous apparent hit (graph6 order)",c,flush=True)
assert c is not None

def integer(x):return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def table(g,H):
    N=dict(g.adjacency())
    idx={v:tuple(i for i in range(6) if H[i]==v) for v in g}
    inside=[v for v in g if not idx[v]]
    o=sorted(g,key=lambda v:(-g.degree(v),v)); c={};sig=set()
    def dfs(i,k):
        if i==len(o):
            if all(len({c[w] for w in N[v]})==2 for v in inside):
                sig.add(tuple((idx[v],c[v],tuple(sorted({c[w] for w in N[v]}))) for v in g if idx[v]))
            return
        v=o[i]
        for x in range(min(k+1,4)):
            if any(c.get(w)==x for w in N[v]):continue
            c[v]=x;dfs(i+1,max(k,x+1));del c[v]
    dfs(0,0)
    tab=np.zeros(12**5,bool)
    for s in sig:
        opts=[];order=[]
        for inds,x,a in s:
            order.extend(inds)
            opts.append([tuple(E.index((x,y)) for y in z)
                         for z in I.product(set(range(4))-{x},repeat=len(inds))
                         if len(set(a).union(z))==2])
        rows=np.array([sum(q,()) for q in I.product(*opts)],np.int32)
        if not len(rows):continue
        rows=rows[:,np.argsort(order)]
        u=norm[rows[:,0,None],rows][:,1:];tab[u@pw]=1;tab[sw[u]@pw]=1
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
for g in tiles.copy():
    for v in g:
        if g.degree(v)!=3:continue
        a,b,c=sorted(g[v]);t=g.copy();t.remove_edges_from([(v,b),(v,c)])
        x=len(g);y=x+1;t.add_edges_from([(v,x),(x,y),(y,v),(x,b),(y,c)]);add(t)

desc=[];left=[];packed=[];back=[]
for k,g in enumerate(tiles):
    H=tuple(v for v in sorted(g) for _ in range(3-g.degree(v)))
    z=table(g,H); autos=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()); done=set()
    for l in I.combinations(range(6),3):
        r=tuple(a for a in range(6) if a not in l)
        L=tuple(H[a] for a in l);R=tuple(H[a] for a in r)
        if min(len(set(L)),len(set(R)))<3:continue
        can=min(tuple(sorted(f[a] for a in L)) for f in autos)
        if can in done:continue
        done.add(can)
        A=z.transpose(l+r).reshape(1728,1728)[flip]
        desc.append((k,L,R))
        left.append([np.flatnonzero(row) for row in A[rep]])
        packed.append(np.packbits(A,axis=1,bitorder="little"))
        # Convention: next_input = wire[t, previous_output].
        # Thus output before the LAST seam is wire[inverse(t), root].
        back.append([[integer(A[np.ix_(wire[p],wire[inv[t],rep])].T)
                      for t in range(6)] for p in range(6)])
K=len(desc)
def build(word,twists):
    G=nx.Graph();off=[];nxt=0
    for i in word:
        g=tiles[desc[i][0]];off.append(nxt)
        G.add_nodes_from(range(nxt,nxt+len(g)));G.add_edges_from((nxt+v,nxt+w) for v,w in g.edges())
        nxt+=len(g)
    for a,p in enumerate(twists):
        b=(a+1)%len(word)
        R=desc[word[a]][2];L=desc[word[b]][1]
        for i in range(3):
            u,v=off[a]+R[W[p][i]],off[b]+L[i]
            if u==v or G.has_edge(u,v):return None
            G.add_edge(u,v)
    assert nx.is_connected(G) and all(deg==3 for _,deg in G.degree())
    return G

classes={}; stats=C.Counter(); emptywords=C.Counter()
def failure(word,twists):
    d=len(word);g=build(word,twists)
    if g is None:stats[d,"invalid empty"]+=1;return
    stats[d,"valid empty"]+=1;emptywords[word]+=1
    sig=(len(g),nx.weisfeiler_lehman_graph_hash(g,iterations=4))
    bucket=classes.setdefault(sig,[])
    if any(nx.is_isomorphic(g,h) for h in bucket):return
    bucket.append(g);c,levels,_=exact(g)
    print("new simple four failure",d,len(g),nx.to_graph6_bytes(g,header=False).strip().decode(),
          "unrestricted",c,"branch nodes",sum(levels),flush=True)
    if c is not None:
        c4,cert,qnodes=exact(g,True)
        print("edges",sorted(tuple(sorted(e)) for e in g.edges()),"colouring",c,
              "independent four result",c4,"branch levels",cert,"quotient nodes",qnodes,flush=True)
        assert c4 is None, (word,twists,"wiring inconsistency")
        raise SystemExit("verified counterexample")

for i in range(K):
    X=np.unpackbits(packed[i][rep],axis=1,bitorder="little").view(bool)
    for t in range(6):
        stats[1,"tests"]+=1
        if not X[np.arange(n),wire[inv[t],rep]].any():failure((i,),(t,))
# A cyclic rotation preserves both the graph and closure existence. Use the
# lexicographically smallest rotation of the (tile, outgoing twist) word.
for i in range(K):
    for j in range(i,K):
        for p in range(6):
            Z=packed[j][wire[p]];Y=np.zeros((n,216),np.uint8)
            for a,ids in enumerate(left[i]):
                if ids.size:Y[a]=np.bitwise_or.reduce(Z[ids],axis=0)
            U=np.unpackbits(Y,axis=1,bitorder="little").view(bool)
            x=int.from_bytes(Y.tobytes(),"little")
            for t in range(6):
                if i==j and t<p:continue
                stats[2,"tests"]+=1
                if not U[np.arange(n),wire[inv[t],rep]].any():failure((i,j),(p,t))
            for k in range(i,K):
                for m,brow in enumerate(back[k]):
                    if i==j and m<p:continue
                    for t,v in enumerate(brow):
                        if k==i or i==j:
                            w=((i,p),(j,m),(k,t))
                            if min(w,w[1:]+w[:1],w[2:]+w[:2])!=w:continue
                        stats[3,"tests"]+=1
                        if not x&v:failure((i,j,k),(p,m,t))
    if i%10==0:print("completed smallest split through",i,"seconds",round(time.monotonic()-start,1),flush=True)
print("split classes",K,"census modulo cyclic rotation",dict(stats),
      "distinct simple four failures",sum(map(len,classes.values())))
assert stats[3,"tests"]==((6*K)**3+2*(6*K))//3
print("most four-failing split triples",[(w,v) for w,v in emptywords.most_common() if len(w)==3][:10])
print("elapsed",round(time.monotonic()-start,2))
```
