```python
import itertools as I, collections as C, random, time
import numpy as np
import networkx as nx

start=time.monotonic()
rng=random.Random(41119)
E=list(I.permutations(range(4),2)); P=list(I.permutations(range(4)))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],np.int32)
tri=np.array(list(I.product(range(12),repeat=3)),np.int32)
wt=np.array([144,12,1]);act=D[:,tri]@wt
rep=np.unique(act.min(axis=0)); n=len(rep)
orb=np.searchsorted(rep,act.min(axis=0));canon=(act==rep[orb]).argmax(axis=0)
tr=(orb[None,:]*1728+act[canon[None,:],rep[:,None]]).ravel()
flip=np.array([E.index((b,a)) for a,b in E])[tri]@wt
W=list(I.permutations(range(3)));wire=np.array([tri[:,p]@wt for p in W])
inv=[W.index(tuple(np.argsort(p))) for p in W]

def pattern(seq):
    d={}
    return bytes(d.setdefault(x,len(d)) for x in seq)

# All 3+3 port splits of the three connected block shapes in the failing
# 4,4,6 decomposition of H. In particular two half-edges at one leaf may
# now belong to the SAME shore, which was not allowed in the atlas census.
gs=[nx.star_graph(3),nx.path_graph(4),nx.cycle_graph(5)]
gs[2].add_edge(0,5)
def tile_tables(g):
    m=len(g);H=tuple(v for v in range(m) for _ in range(3-g.degree(v)))
    N=[list(g[v]) for v in range(m)]
    edges={tuple(sorted(e)) for e in g.edges()}
    for h,v in enumerate(H):N[v].append(m+h);edges.add((v,m+h))
    z=np.zeros((12,)*6,bool); parts=set();quot=0
    def branch(v,c,ed):
        nonlocal quot
        if v<m:
            for j in range(3):
                a=N[v];x,y=sorted((c[a[(j+1)%3]],c[a[(j+2)%3]]));b=c[a[j]]
                if b in (x,y) or (x,y) in ed:continue
                f=lambda k:x if k==y else k
                new={tuple(sorted((f(i),f(h)))) for i,h in ed}|{tuple(sorted((x,b)))}
                branch(v+1,tuple(map(f,c)),new)
            return
        quot+=1;nodes=set(c);ne={i:set() for i in nodes}
        for a,b in ed:ne[a].add(b);ne[b].add(a)
        o=sorted(nodes,key=lambda a:(-len(ne[a]),a));col={}
        boundary=sum(((c[v],c[m+j]) for j,v in enumerate(H)),())
        def paint(i,k):
            if i==len(o):
                ds=[E.index((col[a],col[b])) for a,b in zip(boundary[::2],boundary[1::2])]
                z[tuple(D[:,ds].T)]=True
                return
            a=o[i]
            for b in range(min(4,k+1)):
                if any(col.get(v)==b for v in ne[a]):continue
                col[a]=b;paint(i+1,max(k,b+1));del col[a]
        paint(0,0)
        parts.add(pattern(boundary))
        for _ in range(18):
            col={};k=0
            for a in rng.sample(o,len(o)):
                choices=set(range(k))-{col.get(b,-1) for b in ne[a]}
                if choices and rng.random()<0.78:col[a]=rng.choice(sorted(choices))
                else:col[a]=k;k+=1
            parts.add(pattern(col[a] for a in boundary))
    branch(0,tuple(range(m+6)),edges)
    return H,z,sorted(parts),quot

desc=[]; X=[]; full=[]; sample=[]; shore=[]
for i,g in enumerate(gs):
    H,z,parts,leaves=tile_tables(g)
    autos=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter());done=set()
    for l in I.combinations(range(6),3):
        L=tuple(H[a] for a in l)
        key=min(tuple(sorted(f[v] for v in L)) for f in autos)
        if key in done:continue
        done.add(key)
        r=tuple(a for a in range(6) if a not in l)
        A=z.transpose(l+r).reshape(1728,1728)[flip]
        for t,p in enumerate(W):
            rr=tuple(r[a] for a in p);R=tuple(H[a] for a in rr)
            T=A[:,wire[inv[t]]]
            ix=sum(((2*a+1,2*a) for a in l),())+sum(((2*a,2*a+1) for a in rr),())
            bd=sorted({pattern(v[a] for a in ix) for v in parts})
            by=C.defaultdict(list)
            for b in bd:by[pattern(b[:6])].append(b)
            desc.append((i,L,R));shore.append((pattern(L),pattern(R)))
            X.append(int.from_bytes(np.packbits(T[rep],axis=1,bitorder="little").tobytes(),"little"))
            full.append(np.packbits(T,axis=1,bitorder="little"));sample.append(by)
    print("shape",i,"quotient leaves",leaves,"sampled realizable partitions",len(parts),flush=True)

K=len(X)
def simple(i,j):
    return len(set(zip(shore[i][1],shore[j][0])))==3
def prod(x,j):
    U=np.unpackbits(np.frombuffer(x.to_bytes(n*216,"little"),np.uint8),bitorder="little").reshape(n,1728)
    Y=np.zeros((n,216),np.uint8)
    for a,row in enumerate(U):
        ids=np.flatnonzero(row)
        if len(ids):Y[a]=np.bitwise_or.reduce(full[j][ids],axis=0)
    return int.from_bytes(Y.tobytes(),"little")
def transpose(x):
    U=np.unpackbits(np.frombuffer(x.to_bytes(n*216,"little"),np.uint8),bitorder="little")
    return int.from_bytes(np.packbits(U[tr],bitorder="little").tobytes(),"little")

adj=[[] for _ in X];dg=nx.DiGraph();dg.add_nodes_from(range(K));validpairs=0
for i,j in I.product(range(K),repeat=2):
    if not simple(i,j):continue
    validpairs+=1;y=prod(X[i],j)
    if y&X[i]!=X[i] and y&X[j]!=X[j]:
        adj[i].append(j);dg.add_edge(i,j)
scc=max(nx.strongly_connected_components(dg),key=len)
print("letters",K,"simple adjacencies",validpairs,"nonreducing",dg.number_of_edges(),
      "largest SCC",len(scc),"same-shore-repeat letters",sum(len(set(a))<3 or len(set(b))<3 for _,a,b in desc),
      "setup seconds",round(time.monotonic()-start,1),flush=True)

def amalgamate(a,b):
    # Both local partitions are concrete equality patterns; their assignments
    # are amalgamated by an injection on colours not pinned on the shared seam.
    v=dict(zip(b[:6],a[6:]))
    assert len(v)==len(set(v.values())) and tuple(v[x] for x in b[:6])==tuple(a[6:])
    avail=sorted(set(a[:6])-set(a[6:]));fresh=max(a)+1
    for x in b[6:]:
        if x in v:continue
        if avail and rng.random()<0.12:v[x]=avail.pop(rng.randrange(len(avail)))
        else:v[x]=fresh;fresh+=1
    return pattern(tuple(a[:6])+tuple(v[x] for x in b[6:]))

def certify(word):
    G=nx.Graph();Ls=[];Rs=[];off=0
    for j in word:
        i,L,R=desc[j];g=gs[i];G.add_nodes_from(range(off,off+len(g)))
        G.add_edges_from((off+a,off+b) for a,b in g.edges())
        Ls.append(tuple(off+a for a in L));Rs.append(tuple(off+a for a in R));off+=len(g)
    for h,r in enumerate(Rs):
        for a,b in zip(r,Ls[(h+1)%len(word)]):
            assert a!=b and not G.has_edge(a,b)
            G.add_edge(a,b)
    assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
    N=[tuple(sorted(G[v])) for v in range(len(G))]
    def run(four):
        levels=[0]*(len(G)+1);quotnodes=0
        def search(c,ed,vs):
            nonlocal quotnodes
            levels[len(G)-len(vs)]+=1
            if not vs:
                if not four:return c
                Q={a:set() for a in c}
                for a,b in ed:Q[a].add(b);Q[b].add(a)
                col={}
                def ds(k):
                    nonlocal quotnodes
                    quotnodes+=1
                    if len(col)==len(Q):return tuple(col[a] for a in c)
                    u=max(Q.keys()-col.keys(),key=lambda a:(len({col[b] for b in Q[a] if b in col}),len(Q[a]),-a))
                    for z in range(min(k+1,4)):
                        if any(col.get(b)==z for b in Q[u]):continue
                        col[u]=z;ans=ds(max(k,z+1))
                        if ans is not None:return ans
                        del col[u]
                    return None
                return ds(0)
            best=None
            for v in sorted(vs):
                a=N[v];opts=[]
                for p in range(3):
                    x,y=sorted((c[a[(p+1)%3]],c[a[(p+2)%3]]));z=c[a[p]]
                    if z not in (x,y) and (x,y) not in ed:opts.append((x,y,z))
                if best is None or len(opts)<len(best[1]):best=v,opts
                if not opts:break
            v,opts=best
            for x,y,z in opts:
                f=lambda b:x if b==y else b
                ne={tuple(sorted((f(a),f(b)))) for a,b in ed}|{tuple(sorted((x,z)))}
                ans=search(tuple(map(f,c)),ne,vs-{v})
                if ans is not None:return ans
            return None
        return search(tuple(range(len(G))),{tuple(sorted(e)) for e in G.edges()},set(G)),levels,quotnodes
    c,_,_=run(False)
    assert c is not None and all(c[a]!=c[b] for a,b in G.edges()) and all(len({c[b] for b in G[a]})==2 for a in G)
    d,lev,qn=run(True)
    print("independent result: edges",sorted(tuple(sorted(e)) for e in G.edges()),"colouring",c,
          "four-witness",d,"four-exclusion levels",lev,"quotient-colouring nodes",qn,flush=True)
    assert d is None
    raise SystemExit

# Both halves of a closure carry an explicit realizable partition. Matching
# by the FULL swapped twelve-entry partition closes with no palette bound.
# The resulting actual four-product has a diagonal iff X intersects Y^T.
beam=[];archive=C.defaultdict(list);counts=C.Counter();lens=C.Counter();rich=C.Counter()
for j in sorted(scc):
    types=list(sample[j])
    for _ in range(9):beam.append((X[j],rng.choice(sample[j][rng.choice(types)]),(j,)))
for depth in range(2,10):
    buckets=C.defaultdict(list)
    for x,a,w in beam:
        js=[j for j in adj[w[-1]] if j in scc and pattern(a[6:]) in sample[j]]
        for j in rng.sample(js,min(4,len(js))):
            y=prod(x,j);counts["actual extensions"]+=1
            avail=sample[j][pattern(a[6:])]
            for b in rng.sample(avail,min(2,len(avail))):
                u=amalgamate(a,b);nw=w+(j,);counts["partition amalgamations"]+=1
                key=(u,nw[0],j)
                bucket=buckets[key]
                if any(q&y==q for q,_ in bucket):continue
                bucket[:]=[(q,v) for q,v in bucket if q&y!=y];bucket.append((y,nw))
    survivors=[(x,u,w) for (u,f,l),items in buckets.items() for x,w in items]
    rng.shuffle(survivors)
    # Reserve half the beam for diversity, half for sparse actual products.
    cutoff=min(900,len(survivors))
    beam=survivors[:cutoff//2]+sorted(survivors[cutoff//2:],key=lambda v:v[0].bit_count())[:cutoff-cutoff//2]
    for x,u,w in beam:
        swap=pattern(u[6:]+u[:6]);xt=None
        for y,v in archive.get(swap,()):
            if not (simple(w[-1],v[0]) and simple(v[-1],w[0])):continue
            if xt is None:xt=transpose(x)
            length=len(w)+len(v);lens[length]+=1
            if max(u)>=4:rich[length]+=1
            if not xt&y:certify(w+v)
        archive[u].append((x,w))
    print("half depth",depth,"kept",len(beam),"joint witness closures so far",sum(lens.values()),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if not beam or time.monotonic()-start>225:break
print("joint search",dict(counts),"witness-bearing closure comparisons by length",dict(sorted(lens.items())),
      "of which >=5 distinct colours on the two sewn seams",dict(sorted(rich.items())),
      "four-failures",0,"elapsed",round(time.monotonic()-start,2))
```
