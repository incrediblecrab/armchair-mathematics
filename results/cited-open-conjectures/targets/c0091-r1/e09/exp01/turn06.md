```python
import itertools as I, collections as C, time
import numpy as np
import networkx as nx

t0=time.monotonic()
E=list(I.permutations(range(4),2)); P=list(I.permutations(range(4)))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],np.int32)
rev=np.array([E.index((b,a)) for a,b in E],np.int32)
norm=np.array([next(d for d in D if d[i]==0) for i in range(12)])
sw=D[P.index((0,1,3,2))]
tri=np.array(list(I.product(range(12),repeat=3)),np.int32)
wt=np.array([144,12,1],np.int32)
act=D[:,tri]@wt
rep=np.unique(act.min(axis=0))
orb=np.searchsorted(rep,act.min(axis=0))
targets=act[:,rep].T
flip=rev[tri]@wt
choice=np.array(list(I.product(range(2),repeat=6)),bool)
pw=12**np.arange(4,-1,-1,dtype=np.int32)

def four(g,ports):
    N=[tuple(g[v]) for v in range(len(g))]
    triples=[set(a) for a in N if len(a)==3]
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
spokes=[(v,v+5) for v in range(4,9)];h.add_edges_from(spokes)
s=nx.Graph()
for cy in [(0,1,2),(5,8,9),(3,6,4,7)]:nx.add_cycle(s,cy)
joins=[(0,3),(1,4),(2,5),(6,8),(7,9)];s.add_edges_from(joins)

# B(U)[a,b]: some labelled pair between palette orbits a,b is in U.
# F(U)[a,b]: EVERY such labelled pair is in U.
# Equivariance gives B(UV)=B(U)B(V), without imposing label closure.
# A common bit of F(U)^transpose and B(V) certifies a labelled UV cycle.
def integer(m):
    return int.from_bytes(np.packbits(m,bitorder="little").tobytes(),"little")
def minima(items):
    ans=[]
    for x in sorted(set(items),key=lambda x:(x.bit_count(),x)):
        if not any(x&y==y for y in ans):ans.append(x)
    return ans
def matrix(k):
    return np.unpackbits(np.frombuffer(k.to_bytes((74**2+7)//8,"little"),np.uint8),
                         bitorder="little")[:74**2].reshape(74,74).view(bool)

M=[]; full=[]; B=[]; BF=[]; desc=[]; seen=set()
for name,g,matching in [('H',h,spokes),('TS',s,joins)]:
    for cut in I.combinations(matching,3):
        q=g.copy();q.remove_edges_from(cut)
        if not nx.is_connected(q):continue
        z=four(q,tuple(a for a,b in cut)+tuple(b for a,b in cut))
        for mask in range(8):
            l=tuple(i+3*((mask>>i)&1) for i in range(3));r=tuple((a+3)%6 for a in l)
            A=z.transpose(l+r).reshape(1728,1728)[flip]
            X=A[rep]
            k=np.packbits(X).tobytes()
            if k in seen:continue
            seen.add(k);M.append([np.flatnonzero(row) for row in X])
            full.append(np.packbits(A,axis=1,bitorder="little"))
            T=X[:,targets]
            B.append(integer(T.any(axis=2)))
            BF.append(integer(T.all(axis=2).T))
            desc.append((name,cut,mask))
bmin=minima(B)
print("letters",len(M),"distinct orbit relations",len(set(B)),"minimal",len(bmin),flush=True)

# Exact fixed point of inclusion-minimal orbit projections of nonempty words.
# Since multiplication preserves inclusion, dominated letters can be removed
# from the alphabet for this subsidiary calculation.
def smul(x,y):
    return integer((x.astype(np.uint8)@y)>0)
ar=[matrix(k).astype(np.uint8) for k in bmin]
known=list(bmin); queue=C.deque(known); live=set(known); ne=0
while queue and time.monotonic()-t0<90:
    k=queue.popleft()
    if k not in live:continue
    a=matrix(k)
    for b in ar:
        v=smul(a,b);ne+=1
        if any(v&y==y for y in known):continue
        kills=[y for y in known if y&v==v]
        live.difference_update(kills);live.add(v)
        known=[y for y in known if y in live]+[v]
        queue.append(v)
print("orbit-projection fixed point",not queue,"minimal nonempty-word products",len(known),
      "extensions",ne,flush=True)
n=len(M)
# Enumerate all actual ordered two-tile products. Test first as exact two-tile
# closures, then against the orbit-product minima as prefixes of longer rings.
typ=C.Counter(); fails=[]; mind=1729; counts=[]; badsingle=0;worst=None
for i in range(n):
    for j in range(n):
        Y=np.zeros((len(rep),216),np.uint8)
        for t,ids in enumerate(M[i]):
            if ids.size:Y[t]=np.bitwise_or.reduce(full[j][ids],axis=0)
        U=np.unpackbits(Y,axis=1,bitorder="little").view(bool)
        d=int(U[np.arange(len(rep)),rep]@np.bincount(orb))
        if not d:fails.append((i,j))
        mind=min(mind,d)
        ft=integer(U[:,targets].all(axis=2).T)
        nbad=sum(not(ft&v) for v in known)
        typ[nbad]+=1
        if nbad:
            if worst is None or nbad>worst[0]:worst=(nbad,i,j,ft.bit_count())
            badsingle+=sum(not(ft&v) for v in B)
        counts.append(ft.bit_count())
print("pair minimum exact diagonal",mind,"empty pairs",fails[:10])
print("full orbit rectangles per actual pair, min/median/max",
      min(counts),float(np.median(counts)),max(counts))
print("pairs by number of unmatched orbit-product minima",dict(typ))
print("uncertified triples with distinguished pair",badsingle,"worst",worst)
print("one-letter full-rectangle counts",min(x.bit_count() for x in BF),max(x.bit_count() for x in BF))
print("elapsed",round(time.monotonic()-t0,2))
```
