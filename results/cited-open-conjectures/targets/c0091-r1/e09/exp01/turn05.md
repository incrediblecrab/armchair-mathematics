```python
import itertools as I, collections as C, time
import numpy as np
import networkx as nx

t0 = time.monotonic()
E = list(I.permutations(range(4), 2))
P = list(I.permutations(range(4)))
D = np.array([[E.index((p[a], p[b])) for a,b in E] for p in P], np.int32)
rev = np.array([E.index((b,a)) for a,b in E])
norm = np.array([next(d for d in D if d[i] == 0) for i in range(12)])
sw = D[P.index((0,1,3,2))]
tri = np.array(list(I.product(range(12), repeat=3)), np.int32)
wt = np.array([144,12,1])
rep = np.unique((D[:,tri] @ wt).min(axis=0))
orb = np.searchsorted(rep, (D[:,tri] @ wt).min(axis=0))
mult = np.bincount(orb)
flip = rev[tri] @ wt
choice = np.array(list(I.product(range(2),repeat=6)), bool)
pw = 12**np.arange(4,-1,-1,dtype=np.int32)

def four(g, ports):
    N = [tuple(g[v]) for v in range(len(g))]
    triples = [set(a) for a in N if len(a)==3]
    o=[]; used=set(); before=[]; test=[]
    while len(o)<len(g):
        v=max(set(g)-used,key=lambda v:(
            sum(v in a and a-{v}<=used for a in triples),
            len(used.intersection(N[v])),sum(len(a&used) for a in triples if v in a),
            len(N[v]),-v))
        before.append(tuple(used.intersection(N[v])))
        used.add(v);o.append(v)
        test.append([tuple(a-{v}) for a in triples if v in a and a<=used])
    c=[-1]*len(g); sig=set()
    def dfs(i,k):
        if i==len(g):
            row=[]
            for v in ports:
                a,b=(c[j] for j in N[v])
                lo,hi=sorted((a,b) if a!=b else set(range(4))-{a,c[v]})
                row.append(12*E.index((c[v],lo))+E.index((c[v],hi)))
            sig.add(tuple(row));return
        v=o[i]
        for x in range(min(4,k+1)):
            if any(c[j]==x for j in before[i]):continue
            if any(len({c[a],c[b],x})!=2 for a,b in test[i]):continue
            c[v]=x;dfs(i+1,max(k,x+1))
        c[v]=-1
    dfs(0,0)
    tab=np.zeros(12**5,bool); ss=list(sig)
    for i in range(0,len(ss),256):
        s=np.array(ss[i:i+256],np.int32)
        d=np.where(choice[None,:,:],(s%12)[:,None,:],(s//12)[:,None,:])
        u=norm[d[:,:,0,None],d][:,:,1:]
        tab[u@pw]=1;tab[sw[u]@pw]=1
    tab=tab.reshape((12,)*5)
    z=np.empty((12,)*6,bool)
    for i,p in enumerate(norm):z[i]=tab[np.ix_(p,p,p,p,p)]
    return z

h=nx.Graph([(0,1)])
for a,b,c in [(0,2,4),(0,3,5),(1,2,6),(1,3,7),(2,3,8)]:nx.add_path(h,[a,c,b])
nx.add_cycle(h,range(9,14))
spokes=[(v,v+5) for v in range(4,9)]; h.add_edges_from(spokes)
s=nx.Graph()
for cy in [(0,1,2),(5,8,9),(3,6,4,7)]:nx.add_cycle(s,cy)
joins=[(0,3),(1,4),(2,5),(6,8),(7,9)]; s.add_edges_from(joins)

# For singleton closures do an unrestricted check, without fixing any palette.
# At each branch contract the equal pair and forbid equality with the singleton.
def all_pairs(g):
    n=len(g); N=[tuple(sorted(g[v])) for v in range(n)]
    cnt=[0]*(n+1)
    def f(classes,neq,pending):
        cnt[n-len(pending)]+=1
        if not pending:return True
        best=None
        for v in pending:
            a=N[v]; opts=[]
            for k in range(3):
                x,y=sorted((classes[a[(k+1)%3]], classes[a[(k+2)%3]]))
                z=classes[a[k]]
                if z in (x,y) or (x,y) in neq:continue
                opts.append((x,y,z))
            if best is None or len(opts)<len(best[1]):best=v,opts
            if not opts:break
        v,opts=best
        for x,y,z in opts:
            rem=lambda b:x if b==y else b
            ne={tuple(sorted((rem(a),rem(b)))) for a,b in neq}
            ne.add(tuple(sorted((x,z))))
            if f(tuple(map(rem,classes)),ne,pending-{v}):return True
        return False
    return f(tuple(range(n)),{tuple(sorted(e)) for e in g.edges()},set(g)),cnt
for name,g in [('H',h),('TS',s)]:
    result,levels=all_pairs(g)
    print("unrestricted singleton",name,result,"branch counts",levels,flush=True)

M=[]; full=[]; desc=[]; seen=set()
for name,g,matching in [('H',h,spokes),('TS',s,joins)]:
    for cut in I.combinations(matching,3):
        q=g.copy();q.remove_edges_from(cut)
        if not nx.is_connected(q):continue
        z=four(q,tuple(a for a,b in cut)+tuple(b for a,b in cut))
        for mask in range(8):
            l=tuple(i+3*((mask>>i)&1) for i in range(3))
            r=tuple((a+3)%6 for a in l)
            A=z.transpose(l+r).reshape(1728,1728)[flip]
            B=np.packbits(A,axis=1,bitorder="little")
            x=B[rep].copy()
            if x.tobytes() in seen:continue
            seen.add(x.tobytes());M.append(x);full.append(B);desc.append((name,cut,mask))

def prod(x,j):
    b=full[j]
    u=np.unpackbits(x,axis=1,bitorder="little").view(bool)
    y=np.zeros_like(x)
    for i in range(len(rep)):
        ids=np.flatnonzero(u[i])
        if ids.size:y[i]=np.bitwise_or.reduce(b[ids],axis=0)
    return y
def contains(x,y):
    return not np.any(y & ~x)
def diag(x):
    return int(((x[np.arange(len(rep)),rep//8]>>(rep%8))&1)@mult)
pop=np.array([i.bit_count() for i in range(256)],np.uint8)
def size(x):return int(pop[x].sum())

n=len(M); non=nx.DiGraph(); non.add_nodes_from(range(n))
hist=C.Counter(); failures=[]; pairsize={}; pairmin=1729
for i in range(n):
    for j in range(n):
        x=prod(M[i],j)
        d=diag(x);pairmin=min(pairmin,d)
        if not d:failures.append((i,j))
        a,b=contains(x,M[i]),contains(x,M[j])
        hist[a,b]+=1
        if not (a or b):
            non.add_edge(i,j);pairsize[i,j]=size(x)
print("actual distinct generators",n,"pair reductions (contains left,right)",dict(hist),
      "four-failing pairs",failures[:10],"minimum pair diagonal",pairmin,flush=True)
comps=sorted(nx.strongly_connected_components(non),key=len,reverse=True)
print("nonreducing SCC sizes",list(map(len,comps)),"self arcs",nx.number_of_selfloops(non),flush=True)

# Exact fixed point over words of length >=2, or a bounded search if capped.
# Here every word of that length is a valid graph: the connected blocks have
# six distinct ports. Ignoring unrestricted feasibility in this pass explores
# a SUPERSET of the requested states. A nonempty diagonal rules out either kind
# of counterexample. Conversely an empty diagonal would need a separate witness.
def saturate(alpha,limit,deadline):
    minima=[];queue=C.deque(); live=set(); count=C.Counter(); maxdepth=0
    def insert(x,word):
        nonlocal maxdepth
        d=diag(x)
        if not d:raise RuntimeError(("four-failing word",word,[desc[j] for j in word]))
        sx=size(x)
        for sy,y,w in minima:
            if sy<=sx and contains(x,y):return
        kill={w for sy,y,w in minima if sx<=sy and contains(y,x)}
        if kill:
            minima[:]=[t for t in minima if t[2] not in kill]
            live.difference_update(kill)
        minima.append((sx,x,word));live.add(word);queue.append((x,word))
        count["insertions"]+=1; maxdepth=max(maxdepth,len(word))
    for i,j in I.product(alpha,repeat=2):
        insert(prod(M[i],j),(i,j))
    while queue and count["extensions"]<limit and time.monotonic()<deadline:
        x,w=queue.popleft()
        if w not in live:continue
        for j in alpha:
            count["extensions"]+=1
            insert(prod(x,j),w+(j,))
    print("alphabet",alpha,"complete",not queue,"minimal products",len(minima),
          "max insertion length",maxdepth,"min diagonal",min(diag(x) for _,x,_ in minima),
          dict(count),flush=True)

# Pick a nested alphabet around the sparsest mutually nonreducing edge,
# then expand by bidirectional connectivity to that cycle.
two=[(pairsize[i,j]+pairsize[j,i],i,j) for i,j in non.edges if i<j and non.has_edge(j,i)]
if two:
    _,a,b=min(two);order=[a,b]
elif non.number_of_edges() and not nx.is_directed_acyclic_graph(non):
    order=list(dict.fromkeys(u for u,v in nx.find_cycle(non)))
else:
    order=[min(range(n),key=lambda j:size(M[j]))]
while len(order)<min(12,n):
    def priority(k):
        links=[pairsize[e] for j in order for e in [(j,k),(k,j)] if e in pairsize]
        return (-len(links),sum(links)/max(1,len(links)),size(M[k]),k)
    order.append(min(set(range(n))-set(order),key=priority))
print("chosen actual oriented tiles",[(i,desc[i]) for i in order],flush=True)
for k in (2,4,6,8,12):
    if time.monotonic()-t0>235:break
    saturate(order[:k],3500,min(t0+270,time.monotonic()+35))
print("elapsed",round(time.monotonic()-t0,2))
```
