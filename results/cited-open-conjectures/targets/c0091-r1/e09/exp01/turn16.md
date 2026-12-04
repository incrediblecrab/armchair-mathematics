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
tri=np.array(list(I.product(range(12),repeat=3)),np.int32); wt=np.array([144,12,1])
act=D[:,tri]@wt; rep=np.unique(act.min(axis=0)); n=len(rep)
orb=np.searchsorted(rep,act.min(axis=0)); targets=act[:,rep].T
W=list(I.permutations(range(3))); inv=[W.index(tuple(np.argsort(p))) for p in W]
wire=np.array([tri[:,p]@wt for p in W]); ow=orb[wire[:,rep]];flip=rev[tri]@wt
pw=12**np.arange(4,-1,-1,dtype=np.int32)

def four(g,H):
    idx={v:tuple(i for i in range(6) if H[i]==v) for v in g}
    o=sorted(g,key=lambda v:(-g.degree(v),v));c={};sig=set()
    def dfs(i,k):
        if i==len(o):
            if all(len({c[w] for w in g[v]})==2 for v in g if not idx[v]):
                sig.add(tuple((idx[v],c[v],tuple(sorted({c[w] for w in g[v]}))) for v in g if idx[v]))
            return
        v=o[i]
        for x in range(min(k+1,4)):
            if any(c.get(w)==x for w in g[v]):continue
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

desc=[];left=[];packed=[];B=[];Arow=[]
for k,g in enumerate(tiles):
    H=tuple(v for v in sorted(g) for _ in range(3-g.degree(v)))
    z=four(g,H); autos=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()); done=set()
    for l in I.combinations(range(6),3):
        r=tuple(a for a in range(6) if a not in l)
        L=tuple(H[a] for a in l);R=tuple(H[a] for a in r)
        if min(len(set(L)),len(set(R)))<3:continue
        key=min(tuple(sorted(f[a] for a in L)) for f in autos)
        if key in done:continue
        done.add(key)
        A=z.transpose(l+r).reshape(1728,1728)[flip];X=A[rep]
        desc.append((k,L,R));left.append([np.flatnonzero(row) for row in X])
        packed.append(np.packbits(A,axis=1,bitorder="little"))
        B.append(X[:,targets].any(axis=2));Arow.append(X)
B=np.array(B,np.uint8);K=len(B)
def integer(x):return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def masks(x):
    return np.unpackbits(np.frombuffer(x.to_bytes(10,"little"),np.uint8),bitorder="little")[:n]
def mins(xs):
    a=[]
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any(x&y==y for y in a):a.append(x)
    return a
# Greatest one-sided invariant per last tile: all states in U_j are
# reachable from the WHOLE set U_i for every preceding tile and twist.
U=np.ones((K,n),bool)
for d in range(20):
    front=U[:,ow].reshape(-1,n).astype(np.uint8)
    V=np.array([np.all((front@b)>0,axis=0) for b in B])
    print("guaranteed full orbits by last tile, iteration",d+1,"size range",
          int(V.sum(axis=1).min()),int(V.sum(axis=1).max()),"empty",int((~V.any(axis=1)).sum()))
    assert not (V&~U).any()
    if np.array_equal(U,V):break
    U=V
# More permissive invariant: an antichain of orbit masks, not one mask
# per last tile. It can start at any mask that survives all continuations.
# Generate all one-sided minima from the full palette under all nonempty words.
roots=mins(integer(b.any(axis=0)[w]) for b in B for w in ow)
def settle(seed,limit):
    pool=dict.fromkeys(seed);q=C.deque(pool);count=0
    while q and count<limit:
        x=q.popleft()
        if x not in pool:continue
        a=masks(x)
        for b in B:
            out=(a@b)>0
            for w in ow:
                y=integer(out[w]);count+=1
                if any(z&y==z for z in pool):continue
                for z in [z for z in pool if z&y==y]:del pool[z]
                pool[y]=None;q.append(y)
    return list(pool),not q,count
minfront,closed,cnt=settle(roots,3000000)
print("reachable full-orbit masks, fixed point",closed,"minima",len(minfront),
      "size range",min(map(int.bit_count,minfront)),max(map(int.bit_count,minfront)),
      "extensions",cnt,flush=True)
# If the reachable states from one root contain some invariant mask,
# then after ANY number of tiles there is again a whole such mask.
# To bring the colour labels back to the root, the last tile must
# admit it from at least one state of EACH invariant mask.
F=np.array([masks(x) for x in minfront],np.uint8)
backvec=[]
for j in range(K):
    X=np.unpackbits(packed[j],axis=1,bitorder="little").view(bool)
    back=X[:,rep].T[:,targets].any(axis=2)
    backvec.append(((back.astype(np.uint8)@F.T)>0).all(axis=1))
backvec=np.array(backvec)
print("robust terminal root-orbit counts",int(backvec.sum(axis=1).min()),int(backvec.sum(axis=1).max()))
def immunized(Y):
    u=Y[:,targets].all(axis=2).astype(np.uint8)
    return ((u@F.T)==F.sum(axis=1)).any(axis=1)
# Three consecutive specified prefix letters are not required here:
# two may already immunize some seam labels. A prefix test uses ALL 74
# choices for the root and allows the label to depend on the terminal tile.
uncovered=0;tot=0;weak=C.Counter();worst=[]
for j in range(K):
    for p in range(6):
        Z=packed[j][wire[p]]
        for i in range(K):
            Y=np.zeros((n,216),np.uint8)
            for a,ids in enumerate(left[i]):
                if ids.size:Y[a]=np.bitwise_or.reduce(Z[ids],axis=0)
            strong=immunized(np.unpackbits(Y,axis=1,bitorder="little").view(bool))
            # root wire order differs from the terminal wire order by a twist
            miss=~(backvec[:,ow]&strong).any(axis=2)
            v=int(miss.sum());tot+=miss.size;uncovered+=v
            weak[v]+=1
            if len(worst)<5 and v:worst.append((i,p,j, int(strong.sum()),v))
print("rooted prefix pair / terminal tile / closing twist tests",tot,
      "uncovered",uncovered,"certified arbitrary interior",tot-uncovered,
      "provided fixed point is complete",closed)
print("uncertified terminal choices per prefix, most frequent",weak.most_common(8),
      "examples",worst,"seconds",round(time.monotonic()-t0,2))
```
