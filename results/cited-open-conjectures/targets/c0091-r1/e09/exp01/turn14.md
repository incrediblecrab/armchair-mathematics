```python
import itertools as I, collections as C, time, warnings
import networkx as nx
import numpy as np

start=time.monotonic()
E=list(I.permutations(range(4),2)); P=list(I.permutations(range(4)))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],np.int32)
rev=np.array([E.index((b,a)) for a,b in E]); norm=np.array([next(d for d in D if d[i]==0) for i in range(12)])
sw=D[P.index((0,1,3,2))]
tri=np.array(list(I.product(range(12),repeat=3)),np.int32); wt=np.array([144,12,1])
act=D[:,tri]@wt; rep=np.unique(act.min(axis=0)); n=len(rep)
orb=np.searchsorted(rep,act.min(axis=0)); canon=(act==rep[orb]).argmax(axis=0)
W=list(I.permutations(range(3))); inv=[W.index(tuple(np.argsort(p))) for p in W]
wire=np.array([tri[:,p]@wt for p in W]);flip=rev[tri]@wt
pw=12**np.arange(4,-1,-1,dtype=np.int32)
def table(g,H):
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

desc=[];left=[];packed=[]
for k,g in enumerate(tiles):
    H=tuple(v for v in sorted(g) for _ in range(3-g.degree(v)))
    z=table(g,H); autos=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()); done=set()
    for l in I.combinations(range(6),3):
        r=tuple(a for a in range(6) if a not in l)
        L=tuple(H[a] for a in l);R=tuple(H[a] for a in r)
        if min(len(set(L)),len(set(R)))<3:continue
        key=min(tuple(sorted(f[a] for a in L)) for f in autos)
        if key in done:continue
        done.add(key)
        A=z.transpose(l+r).reshape(1728,1728)[flip]
        desc.append((k,L,R));left.append([np.flatnonzero(row) for row in A[rep]])
        packed.append(np.packbits(A,axis=1,bitorder="little"))
K=len(desc)
# Every four-block closure is simple, connected and cubic: each pair of
# successive blocks is distinct and shares exactly one matching of three ports.
# Minimize two-letter products before checking the two remaining wire orders.
# If some two minima are incompatible, revisit their supersets rather than
# assuming a four-failing minimum rules out colourings of the supersets.
pop=np.array([i.bit_count() for i in range(256)],np.uint8)
entries={}
for j in range(K):
    for p in range(6):
        Z=packed[j][wire[p]]
        for i in range(K):
            Y=np.zeros((n,216),np.uint8)
            for a,ids in enumerate(left[i]):
                if ids.size:Y[a]=np.bitwise_or.reduce(Z[ids],axis=0)
            x=int.from_bytes(Y.tobytes(),"little")
            if x not in entries:entries[x]=[(i,p,j)]
            else:entries[x].append((i,p,j))
print("split classes",K,"two-block products",6*K*K,"distinct",len(entries),
      "setup seconds",round(time.monotonic()-start,1),flush=True)
xs=sorted(entries,key=int.bit_count);ms=[];covers=[]
# A restricted set of positions is an exact rejection filter for inclusion.
raw=np.array([np.frombuffer(x.to_bytes(n*216,"little"),np.uint8) for x in xs])
rng=np.random.default_rng(411)
sample=rng.choice(n*1728,1024,replace=False)
S=np.packbits((raw[:,sample//8]>>(sample%8))&1,axis=1,bitorder="little")
sk=[int.from_bytes(v.tobytes(),"little") for v in S]
for i,x in enumerate(xs):
    a=sk[i]; found=None
    for m in ms:
        if sk[m]&a==sk[m] and xs[m]&x==xs[m]:found=m;break
    if found is None:ms.append(i);found=i
    covers.append(found)
print("two-block minima",len(ms),"min/max compressed rows",xs[ms[0]].bit_count(),xs[ms[-1]].bit_count(),
      "seconds",round(time.monotonic()-start,1),flush=True)

# Exact negative check after bit-parallel positive filters. A bit in inc[s]
# identifies a left matrix containing that particular labelled transition.
U=np.unpackbits(raw[ms],axis=1,bitorder="little").view(bool)
inc=np.packbits(U.T,axis=1,bitorder="little")
frequency=U.sum(axis=0)
# Different leading positions favour different thin relations; select a
# small group of probes per right matrix if a greedy global order misses.
probes=list(np.argsort(-frequency.astype(np.int32),kind="stable")[:128])
for row in U:
    j=np.flatnonzero(row)
    if len(j):probes.extend(j[rng.integers(len(j),size=3)])
probes=np.unique(probes)
incids=[int.from_bytes(inc[s].tobytes(),"little") for s in probes]
full=(1<<len(ms))-1
def unmatched(yrow):
    possible=full
    for j in np.flatnonzero(yrow[probes]):
        possible &= ~incids[j]
        if not possible:return []
    yi=int.from_bytes(np.packbits(yrow,bitorder="little").tobytes(),"little")
    miss=[]
    while possible:
        b=possible&-possible;possible-=b;m=b.bit_length()-1
        if not xs[ms[m]]&yi:miss.append(m)
    return miss
# Index the transpose with BOTH joins represented on a common labelled palette.
peridx=np.array([orb[wire[p]][None,:]*1728+act[canon[wire[p]][None,:],wire[inv[t],rep][:,None]]
                 for p,t in I.product(range(6),repeat=2)],np.int32).reshape(36,-1)
missing=[];tested=0
for hidx,h in enumerate(ms):
    mat=U[hidx]
    for v,ix in enumerate(peridx):
        un=unmatched(mat[ix]);tested+=len(ms)
        missing.extend((a,hidx,*divmod(v,6)) for a in un)
    if time.monotonic()-start>175:
        print("coverage cutoff",hidx+1,"of",len(ms),flush=True);break
print("minimum comparisons",tested,"out of",36*len(ms)**2,"four-empty",
      len(missing),"example backpointers",
      [(entries[xs[ms[a]]][0],p,entries[xs[ms[b]]][0],t) for a,b,p,t in missing[:8]],
      "seconds",round(time.monotonic()-start,1),flush=True)

# For unrestricted comparisons, an equality state represents a FAMILY of
# seam partitions: equalities forced by the local choice of majority pairs,
# plus inequalities. Unconstrained components can use separate fresh colours.
# This avoids enumerating identifications irrelevant to the next seam.
def reduce_state(labels,edges,keep):
    out={};ids=[]
    for i in keep:
        a=labels[i]
        if a not in out:out[a]=len(out)
        ids.append(out[a])
    return tuple(ids),tuple(sorted({tuple(sorted((out[x],out[y]))) for x,y in edges if x in out and y in out}))
def glue(st,other,terminal=False):
    a,e=st;b,f=other
    lab=list(range(max(a)+1+max(b)+1));off=max(a)+1
    def merge(x,y):
        x,y=lab[x],lab[y]
        if x!=y:
            for i,z in enumerate(lab):
                if z==y:lab[i]=x
    for x,y in zip(a[6:],b[:6]):merge(x,y+off)
    if terminal:
        for x,y in zip(a[:6],b[6:]):merge(x,y+off)
    ed={tuple(sorted((lab[x],lab[y]))) for x,y in e}|{tuple(sorted((lab[x+off],lab[y+off]))) for x,y in f}
    if any(x==y for x,y in ed):return None
    ids=tuple(lab[x] for x in a[:6])+tuple(lab[y+off] for y in b[6:])
    return reduce_state(ids,ed,range(12))
def local(j,p):
    k,L,R=desc[j];g=tiles[k];off=len(g)
    N={v:list(g[v]) for v in g};edges=set(tuple(sorted(e)) for e in g.edges())
    for i,v in enumerate(L+R):N[v].append(off+i);edges.add((v,off+i))
    inds=sum(((off+i,L[i]) for i in range(3)),())+sum(((R[a],off+3+a) for a in W[p]),())
    ans=set()
    def dfs(v,c,ed):
        if v==off:
            ans.add(reduce_state(c,ed,inds));return
        for i in range(3):
            x,y=sorted((c[N[v][(i+1)%3]],c[N[v][(i+2)%3]]));z=c[N[v][i]]
            if z in (x,y) or (x,y) in ed:continue
            f=lambda a:x if a==y else a
            ed2={tuple(sorted((f(a),f(b)))) for a,b in ed}|{tuple(sorted((x,z)))}
            dfs(v+1,tuple(map(f,c)),ed2)
    dfs(0,tuple(range(off+6)),edges)
    return ans
cache={}
def families(j,p):
    if (j,p) not in cache:cache[j,p]=local(j,p)
    return cache[j,p]
def unrestricted(w):
    # Meet in the middle; combine on both seams for the final test.
    sides=[]
    for (a,p),(b,t) in [w[:2],w[2:]]:
        states={u for x in families(a,p) for y in families(b,t) if (u:=glue(x,y)) is not None}
        sides.append(states)
    return any(glue(x,y,True) is not None for x in sides[0] for y in sides[1])
sup=C.defaultdict(list)
for i,m in enumerate(covers):sup[m].append(i)
found=[];nempty=0;freechecked=0;completed=True
for a,b,p,t in missing:
    if time.monotonic()-start>255:completed=False;break
    ix=peridx[6*p+t]
    for j in sup[ms[b]]:
        yr=np.unpackbits(raw[j],bitorder="little")[ix]
        ya=int.from_bytes(np.packbits(yr,bitorder="little").tobytes(),"little")
        for i in sup[ms[a]]:
            if xs[i]&ya:continue
            nempty+=len(entries[xs[i]])*len(entries[xs[j]])
            for i1,s,i2 in entries[xs[i]]:
                for j1,v,j2 in entries[xs[j]]:
                    w=((i1,s),(i2,p),(j1,v),(j2,t))
                    if min(w[d:]+w[:d] for d in range(4))!=w:continue
                    freechecked+=1
                    if unrestricted(w):
                        found.append(w)
                        print("candidate tiles",[(list(tiles[desc[k][0]].edges()),desc[k][1:],W[t]) for k,t in w],flush=True)
    if found:break
print("superset scan complete for all minima tested",completed and not found,
      "exact empty ordered length-four words",nempty,
      "cyclically canonical empty words checked by unrestricted seam amalgamation",freechecked,
      "unrestricted hits",found[:3],"elapsed",round(time.monotonic()-start,2))
```
