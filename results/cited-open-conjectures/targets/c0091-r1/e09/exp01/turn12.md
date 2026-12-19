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
rep=np.unique(act.min(axis=0)); n=len(rep); assert n==74
orb=np.searchsorted(rep,act.min(axis=0)); target=act[:,rep].T
flip=rev[tri]@wt; W=list(I.permutations(range(3)))
wire=np.array([tri[:,p]@wt for p in W]); ow=orb[wire[:,rep]]
pw=12**np.arange(4,-1,-1,dtype=np.int32)

def integer(x):return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def mat(k):
    return np.unpackbits(np.frombuffer(k.to_bytes((n*n+7)//8,"little"),np.uint8),
                         bitorder="little")[:n*n].reshape(n,n)
def images(m):return [integer(m[np.ix_(a,b)]) for a in ow for b in ow]
def mins(xs):
    ans=[]
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any(x&y==y for y in ans):ans.append(x)
    return ans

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
        a,b,c=sorted(g[v]); t=g.copy();t.remove_edges_from([(v,b),(v,c)])
        x=len(g);y=x+1;t.add_edges_from([(v,x),(x,y),(y,v),(x,b),(y,c)]);add(t)

desc=[];left=[];packed=[];B=[];back=[];singleB=[]
for k,g in enumerate(tiles):
    H=tuple(v for v in sorted(g) for _ in range(3-g.degree(v)))
    z=table(g,H)
    autos=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    done=set()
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
        b=A[rep][:,target].any(axis=2)
        B.extend(images(b))
        back.append([[integer(A[np.ix_(wire[p],wire[t,rep])].T) for t in range(6)] for p in range(6)])
        singleB.append(set(images(b.T)))
K=len(desc)
bm=mins(B);todo=set(bm);canon=[]
while todo:
    k=next(iter(todo));imgs=images(mat(k));canon.append(min(imgs));todo.difference_update(imgs)
right=[mat(k)[p] for k in sorted(canon) for p in ow]
live={k:mat(k) for k in canon};queue=C.deque(sorted(live));ne=0
while queue and time.monotonic()-start<45:
    k=queue.popleft()
    if k not in live:continue
    u=live[k]
    for v in right:
        w=(u@v)>0;j=integer(w);ne+=1
        if any(j&y==y for y in bm):continue
        imgs=set(images(w));key=min(imgs)
        bm=[y for y in bm if not any(y&x==x for x in imgs)]+list(imgs)
        for old in list(live):
            if any(old&x==x for x in imgs):del live[old]
        live[key]=mat(key);queue.append(key)
closed=not queue
resid=[integer(mat(k).T) for k in bm]
print("physical tile shapes",len(tiles),"split classes modulo graph isomorphism",K,
      "orbit fixed point complete",closed,"minima",len(bm),"extensions",ne,
      "empty projected product reached",0 in bm,flush=True)

def build(word,twists):
    G=nx.Graph();off=[];nxt=0
    for i in word:
        g=tiles[desc[i][0]];off.append(nxt)
        G.add_nodes_from(nxt+v for v in g);G.add_edges_from((nxt+v,nxt+w) for v,w in g.edges())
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
def free(g,withfour=False):
    N=[tuple(sorted(g[v])) for v in range(len(g))];levels=[0]*(len(g)+1)
    def visit(c,ed,vs):
        levels[len(g)-len(vs)]+=1
        if not vs:
            if not withfour:return c
            q=nx.Graph();q.add_nodes_from(c);q.add_edges_from(ed);col={}
            def color():
                if len(col)==len(q):return tuple(col[x] for x in c)
                v=max(set(q)-col.keys(),key=lambda v:(len({col[w] for w in q[v] if w in col}),q.degree(v),-v))
                for x in range(min(4,1+len(set(col.values())))):
                    if any(col.get(w)==x for w in q[v]):continue
                    col[v]=x
                    ans=color()
                    if ans is not None:return ans
                    del col[v]
                return None
            return color()
        best=None
        for v in vs:
            opts=[]
            for i in range(3):
                x,y=sorted((c[N[v][(i+1)%3]],c[N[v][(i+2)%3]]));z=c[N[v][i]]
                if z not in (x,y) and (x,y) not in ed:opts.append((x,y,z))
            if best is None or len(opts)<len(best[1]):best=v,opts
            if not opts:break
        v,opts=best
        for x,y,z in opts:
            f=lambda a:x if a==y else a
            ed2={tuple(sorted((f(a),f(b)))) for a,b in ed}|{tuple(sorted((x,z)))}
            ans=visit(tuple(map(f,c)),ed2,vs-{v})
            if ans is not None:return ans
        return None
    return visit(tuple(range(len(g))),{tuple(sorted(e)) for e in g.edges()},set(g)),levels
classes={}; stats=C.Counter()
def failure(word,twists):
    g=build(word,twists);d=len(word)
    if g is None:stats[d,"invalid empty"]+=1;return
    stats[d,"valid empty"]+=1
    sig=(len(g),nx.weisfeiler_lehman_graph_hash(g,iterations=4))
    bucket=classes.setdefault(sig,[])
    if any(nx.is_isomorphic(g,h) for h in bucket):return
    bucket.append(g);c,levels=free(g)
    print("new simple four failure",d,len(g),nx.to_graph6_bytes(g,header=False).strip().decode(),
          "unrestricted",c,"branch nodes",sum(levels),flush=True)
    if c is not None:
        assert all(c[u]!=c[v] for u,v in g.edges()) and all(len({c[w] for w in g[v]})==2 for v in g)
        c4,cert=free(g,True)
        assert c4 is None
        print("COUNTEREXAMPLE edges",sorted(tuple(sorted(e)) for e in g.edges()),
              "colouring",c,"four-exclusion branch levels",cert,flush=True)
        raise SystemExit
for i in range(K):
    X=np.unpackbits(packed[i][rep],axis=1,bitorder="little").view(bool)
    for t in range(6):
        stats[1,"tests"]+=1
        if not X[np.arange(n),wire[t,rep]].any():failure((i,),(t,))

hard=nx.MultiDiGraph();hard.add_nodes_from(range(K))
pairs=0;direct3=0;covered3=0;examples=[]
for j in range(K):
    for p in range(6):
        Z=packed[j][wire[p]]
        for i in range(K):
            Y=np.zeros((n,216),np.uint8)
            for a,ids in enumerate(left[i]):
                if ids.size:Y[a]=np.bitwise_or.reduce(Z[ids],axis=0)
            U=np.unpackbits(Y,axis=1,bitorder="little").view(bool);pairs+=1
            for t in range(6):
                stats[2,"tests"]+=1
                if not U[np.arange(n),wire[t,rep]].any():failure((i,j),(p,t))
            F=integer(U[:,target].all(axis=2))
            if closed and all(F&v for v in resid):
                covered3+=36*K;continue
            hard.add_edge(i,j,key=p)
            x=int.from_bytes(Y.tobytes(),"little")
            for k in range(K):
                if all(F&v for v in singleB[k]):
                    covered3+=36;continue
                for m,brow in enumerate(back[k]):
                    for t,v in enumerate(brow):
                        direct3+=1
                        if not x&v:
                            failure((i,j,k),(p,m,t))
                            if len(examples)<10:examples.append(((i,j,k),(p,m,t)))
    if time.monotonic()-start>235:
        print("pair scan capped after right split",j,flush=True);break
print("exact pair products",pairs,"of",6*K*K,"singleton and pair and failure census",dict(stats),
      "triples via rectangle",covered3,"triples via exact label match",direct3,flush=True)
print("uncertified pair adjacencies",hard.number_of_edges(),"SCC sizes",
      sorted((len(s) for s in nx.strongly_connected_components(hard)),reverse=True),
      "directed loops",nx.number_of_selfloops(hard),"first empty triples",examples,flush=True)
print("elapsed",round(time.monotonic()-start,2))
```
