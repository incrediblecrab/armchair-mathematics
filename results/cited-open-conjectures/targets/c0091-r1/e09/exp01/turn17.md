```python
import itertools as I, collections as C, time, random
import networkx as nx
import numpy as np

start=time.monotonic()
rng=random.Random(411)
H=nx.Graph([(0,1)])
for a,b,v in [(0,2,4),(0,3,5),(1,2,6),(1,3,7),(2,3,8)]:
    nx.add_path(H,[a,v,b])
nx.add_cycle(H,range(9,14))
H.add_edges_from((v,v+5) for v in range(4,9))

# Start on an actual four-failing three-block ring, rather than a sparse
# pair chosen without regard to whether it can occur in a failing ring.
decomps=[]
for A in I.combinations(range(14),4):
    if not nx.is_connected(H.subgraph(A)):continue
    for B in I.combinations(sorted(set(H)-set(A)),4):
        if B<=A or not nx.is_connected(H.subgraph(B)):continue
        S=(A,B,tuple(sorted(set(H)-set(A)-set(B))))
        if not nx.is_connected(H.subgraph(S[2])):continue
        seams=[sorted((v,w) for v in S[i] for w in H[v] if w in S[(i+1)%3]) for i in range(3)]
        if all(len(e)==len({a for a,b in e})==len({b for a,b in e})==3 for e in seams):
            decomps.append((S,seams))
print("ordered 4,4,6 decompositions of H with A<B",len(decomps),flush=True)
S,seams=min(decomps)
print("anchor blocks",S,"seams",seams,flush=True)

E=list(I.permutations(range(4),2));P=list(I.permutations(range(4)))
d=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P])
tri=np.array(list(I.product(range(12),repeat=3)));w=np.array([144,12,1])
rep=np.unique((d[:,tri]@w).min(axis=0)); n=len(rep)
flip=np.array([E.index((b,a)) for a,b in E])[tri]@w
W=list(I.permutations(range(3)));wire=np.array([tri[:,p]@w for p in W])
def reduce(c):
    ren={}
    return tuple(ren.setdefault(x,len(ren)) for x in c)
def eqtypes(S,internal,L,R):
    m=len(S);idx={v:i for i,v in enumerate(S)}
    edges=[(idx[a],idx[b]) for a,b in internal]
    N=[[] for _ in range(m)]
    for a,b in edges:N[a].append(b);N[b].append(a)
    for i,v in enumerate(L+R):
        a,b=idx[v],m+i;N[a].append(b);edges.append((a,b))
    assert all(len(q)==3 for q in N)
    keep=sum(((m+i,idx[L[i]]) for i in range(3)),())+sum(((idx[R[i]],m+3+i) for i in range(3)),())
    out=set()
    def f(i,c,ed):
        if i==m:
            ids=[c[j] for j in keep]; name={x:k for k,x in enumerate(dict.fromkeys(ids))}
            # Keep ALL classes and inequalities here, including interior ones.
            # A local unrestricted witness can then be checked/extended exactly.
            bd=tuple(name[x] for x in ids)
            for x in c:name.setdefault(x,len(name))
            out.add((bd,tuple(sorted(tuple(sorted((name[a],name[b]))) for a,b in ed)),len(name)))
            return
        a=N[i]
        for j in range(3):
            x,y=sorted((c[a[(j+1)%3]],c[a[(j+2)%3]]));z=c[a[j]]
            if z in (x,y) or (x,y) in ed:continue
            rem=lambda b:x if b==y else b
            ne={tuple(sorted((rem(a),rem(b)))) for a,b in ed}|{tuple(sorted((x,z)))}
            f(i+1,tuple(map(rem,c)),ne)
    f(0,tuple(range(m+6)),{tuple(sorted(e)) for e in edges})
    return sorted(out)

def four(types):
    # Independent of the unrestricted sampler: enumerate every four-colouring
    # of each equality quotient, including its non-boundary classes.
    A=np.zeros((1728,1728),bool)
    for bd,ed,h in types:
        N=[set() for _ in range(h)]
        for a,b in ed:N[a].add(b);N[b].add(a)
        o=sorted(range(h),key=lambda j:-len(N[j]));c=[-1]*h
        def dfs(i,k):
            if i==h:
                x=np.array([E.index((c[bd[j]],c[bd[j+1]])) for j in range(0,12,2)])
                A[d[:,x[:3]]@w,d[:,x[3:]]@w]=1
                return
            a=o[i]
            for z in range(min(k+1,4)):
                if any(c[b]==z for b in N[a]):continue
                c[a]=z;dfs(i+1,max(k,z+1));c[a]=-1
        dfs(0,0)
    return A

desc=[];local=[];X=[];B=[];seen=set();original=[]
for i in range(3):
    left=tuple(v for _,v in seams[i-1]);right=tuple(v for v,_ in seams[i])
    edges=sorted(H.subgraph(S[i]).edges())
    for direction,(l,r) in enumerate([(left,right),(right,left)]):
        types=eqtypes(S[i],edges,l,r); A=four(types)
        for t,p in enumerate(W):
            # Put the outgoing wire permutation into the letter itself.
            inv=W.index(tuple(np.argsort(p)))
            T=A[:,wire[inv]];x=np.packbits(T[rep],axis=1,bitorder="little")
            eq=tuple(sorted((b[:6]+sum((b[6+2*j:8+2*j] for j in p),()),e,h) for b,e,h in types))
            key=(x.tobytes(),eq)
            if key in seen:
                k=next(j for j in range(len(X)) if X[j]==int.from_bytes(x.tobytes(),"little") and local[j]==eq)
            else:
                k=len(X);seen.add(key);X.append(int.from_bytes(x.tobytes(),"little"))
                B.append(np.packbits(T,axis=1,bitorder="little"));local.append(eq)
                desc.append((i,direction,t))
            if direction==t==0:original.append(k)
K=len(X)
def prod(x,j):
    rows=np.unpackbits(np.frombuffer(x.to_bytes(n*216,"little"),np.uint8),bitorder="little").reshape(n,1728)
    y=np.zeros((n,216),np.uint8)
    for i,row in enumerate(rows):
        ids=np.flatnonzero(row)
        if ids.size:y[i]=np.bitwise_or.reduce(B[j][ids],axis=0)
    return int.from_bytes(y.tobytes(),"little")
diagmask=sum(1<<(1728*i+int(s)) for i,s in enumerate(rep))
anchor=prod(prod(X[original[0]],original[1]),original[2])
assert not anchor&diagmask
adj=[[] for _ in range(K)];pairs={}
for i,j in I.product(range(K),repeat=2):
    y=prod(X[i],j);pairs[i,j]=y
    if y&X[i]!=X[i] and y&X[j]!=X[j]:adj[i].append(j)
Dg=nx.DiGraph()
Dg.add_nodes_from(range(K));Dg.add_edges_from((i,j) for i in range(K) for j in adj[i])
scc=max(nx.strongly_connected_components(Dg),key=len)
print("oriented letters",K,"anchor",original,"nonreducing arcs",Dg.number_of_edges(),
      "largest actual SCC",len(scc),"local majority-quotient counts",sorted(set(map(len,local))),flush=True)

# a is an ACTUAL equality partition on the root/current seam. Pin the
# next tile's six inputs to its current colours. On a closure-directed
# attempt, pin all six outputs to the root too. Other classes may use
# fresh colours or any compatible old colour, with no palette cap.
def extend(a,j,close):
    order=list(range(len(local[j])));rng.shuffle(order)
    for h in order:
        bd,ed,k=local[j][h];c=[-1]*k
        for v,z in zip(bd[:6]+(bd[6:] if close else ()),a[6:]+(a[:6] if close else ())):
            if c[v]!=-1 and c[v]!=z:break
            c[v]=z
        else:
            if any(c[x]>=0 and c[x]==c[y] for x,y in ed):continue
            nxt=max(a)+1
            for v in rng.sample(range(k),k):
                if c[v]>=0:continue
                forbidden={c[y] for x,y in ed if x==v}|{c[x] for x,y in ed if y==v}
                avail=sorted(set(range(nxt))-forbidden)
                if avail and rng.random()<0.45:c[v]=rng.choice(avail)
                else:c[v]=nxt;nxt+=1
            assert all(c[x]!=c[y] for x,y in ed)
            new=reduce(a[:6]+tuple(c[v] for v in bd[6:]))
            if close:assert new[:6]==new[6:]
            return new
    return None

def exact_graph(word):
    G=nx.Graph();Ls=[];Rs=[];off=0
    for j in word:
        i,direction,t=desc[j];s=S[i];rename={v:k+off for k,v in enumerate(s)};off+=len(s)
        G.add_nodes_from(rename.values());G.add_edges_from((rename[a],rename[b]) for a,b in H.subgraph(s).edges())
        l=tuple(rename[v] for _,v in seams[i-1]);r=tuple(rename[v] for v,_ in seams[i])
        if direction:l,r=r,l
        Ls.append(l);Rs.append(tuple(r[a] for a in W[t]))
    for h,r in enumerate(Rs):
        for a,b in zip(r,Ls[(h+1)%len(word)]):
            if a==b or G.has_edge(a,b):return None
            G.add_edge(a,b)
    assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
    return G
def certify(g):
    N=[tuple(sorted(g[v])) for v in range(len(g))]
    def run(four):
        levels=[0]*(len(g)+1)
        def dfs(c,ed,vs):
            levels[len(g)-len(vs)]+=1
            if not vs:
                if not four:return c
                Q=nx.Graph();Q.add_nodes_from(c);Q.add_edges_from(ed);col={}
                def ds(k):
                    if len(col)==len(Q):return tuple(col[a] for a in c)
                    u=max(Q.nodes-col.keys(),key=lambda a:(len({col[b] for b in Q[a] if b in col}),len(Q[a]),-a))
                    for z in range(min(k+1,4)):
                        if any(col.get(b)==z for b in Q[u]):continue
                        col[u]=z;ans=ds(max(k,z+1))
                        if ans is not None:return ans
                        del col[u]
                    return None
                return ds(0)
            opts=[]
            for v in sorted(vs):
                tmp=[]
                for p in range(3):
                    a=N[v];x,y=sorted((c[a[(p+1)%3]],c[a[(p+2)%3]]));z=c[a[p]]
                    if z not in (x,y) and (x,y) not in ed:tmp.append((x,y,z))
                opts.append((len(tmp),v,tmp))
            _,v,tmp=min(opts)
            for x,y,z in tmp:
                f=lambda b:x if b==y else b
                ne={tuple(sorted((f(a),f(b)))) for a,b in ed}|{tuple(sorted((x,z)))}
                ans=dfs(tuple(map(f,c)),ne,vs-{v})
                if ans is not None:return ans
            return None
        return dfs(tuple(range(len(g))),{tuple(sorted(e)) for e in g.edges()},set(g)),levels
    c,levels=run(False)
    if c is None:return None,levels
    assert all(c[a]!=c[b] for a,b in g.edges()) and all(len({c[b] for b in g[a]})==2 for a in g)
    z,levels=run(True);assert z is None
    return c,levels

g=exact_graph(original);assert nx.is_isomorphic(g,H)
print("anchor unrestricted exclusion",certify(g),flush=True)
# Beam search: within the SAME endpoint partition and validity/continuation
# key, retain inclusion-minimal four-products and a rebuilding word.
# All lengths >=3 are automatically simple here. The beam is not exhaustive.
beam=[]
for j in sorted(scc):
    for bd,ed,k in rng.sample(list(local[j]),min(6,len(local[j]))):
        beam.append((X[j],reduce(bd),(j,)))
stats=C.Counter();hist=C.Counter();failclasses=[]
for depth in range(2,18):
    pool=C.defaultdict(list)
    for x,a,word in beam:
        last=word[-1];opts=sorted(set(adj[last])&scc)
        opts=rng.sample(opts,min(4,len(opts)))
        if not opts:continue
        for j in opts:
            y=pairs[last,j] if depth==2 else prod(x,j)
            nw=word+(j,);stats["products"]+=1
            if not y&diagmask and depth>=3:
                stats["empty labelled diagonal"]+=1;G=exact_graph(nw)
                if not any(len(F)==len(G) and nx.is_isomorphic(G,F) for F in failclasses):
                    failclasses.append(G);c,levels=certify(G)
                    if c is not None:
                        print("VERIFIED",sorted(G.edges()),c,levels,flush=True);raise SystemExit
            cl=extend(a,j,True)
            if cl is not None:
                stats["witness-closing extensions"]+=1
                if depth>=3:
                    assert y&diagmask
                    hist[depth]+=1
            b=extend(a,j,False)
            if b is None:continue
            stats["realizable extensions"]+=1
            # At depth 2 the base pair, including its overlap pattern, stays
            # distinguished; at depth >=3 every further closure is simple.
            key=(j,b,nw[0] if depth==2 else -1)
            bucket=pool[key]
            if any(q&y==q for q,w in bucket):continue
            bucket[:]=[(q,w) for q,w in bucket if q&y!=y];bucket.append((y,nw))
    candidates=[(v,b,w) for (j,b,f),items in pool.items() for v,w in items]
    rng.shuffle(candidates)
    candidates.sort(key=lambda t:(t[0].bit_count()//1500,-len(set(t[1]))))
    beam=candidates[:110]
    if not beam:break
print("joint witness/actual-product beam",dict(stats),"closing witnesses by depth",dict(sorted(hist.items())),
      "distinct simple empty-diagonal graphs reached in beam",len(failclasses),"seconds",round(time.monotonic()-start,2))
```
