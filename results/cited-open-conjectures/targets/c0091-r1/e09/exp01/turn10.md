```python
import itertools as I, time, collections as C
import numpy as np
import networkx as nx

t0=time.monotonic()
E=list(I.permutations(range(4),2)); P=list(I.permutations(range(4)))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],np.int32)
rev=np.array([E.index((b,a)) for a,b in E])
norm=np.array([next(d for d in D if d[i]==0) for i in range(12)])
sw=D[P.index((0,1,3,2))]
tri=np.array(list(I.product(range(12),repeat=3)),np.int32)
wt=np.array([144,12,1])
act=D[:,tri]@wt
rep=np.unique(act.min(axis=0)); n=len(rep)
orb=np.searchsorted(rep,act.min(axis=0)); target=act[:,rep].T
flip=rev[tri]@wt
W=list(I.permutations(range(3)))
wire=np.array([tri[:,p]@wt for p in W])
choice=np.array(list(I.product(range(2),repeat=6)),bool)
pw=12**np.arange(4,-1,-1,dtype=np.int32)

def four(g,ports):
    N=dict(g.adjacency()); triples=[set(a) for a in N.values() if len(a)==3]
    o=[]; used=set(); before=[]; test=[]
    while len(o)<len(g):
        v=max(set(g)-used,key=lambda v:(
            sum(v in a and a-{v}<=used for a in triples),len(used.intersection(N[v])),
            sum(len(a&used) for a in triples if v in a),len(N[v]),-v))
        before.append(tuple(used.intersection(N[v]))); used.add(v);o.append(v)
        test.append([tuple(a-{v}) for a in triples if v in a and a<=used])
    c={};sig=set()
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
            if any(c[j]==x for j in before[i]) or any(len({c[a],c[b],x})!=2 for a,b in test[i]):continue
            c[v]=x;dfs(i+1,max(k,x+1))
    dfs(0,0)
    tab=np.zeros(12**5,bool); ss=list(sig)
    for i in range(0,len(ss),256):
        s=np.array(ss[i:i+256],np.int32)
        d=np.where(choice[None,:,:],(s%12)[:,None,:],(s//12)[:,None,:])
        u=norm[d[:,:,0,None],d][:,:,1:]
        tab[u@pw]=1;tab[sw[u]@pw]=1
    tab=tab.reshape((12,)*5); z=np.empty((12,)*6,bool)
    for i,p in enumerate(norm):z[i]=tab[np.ix_(p,p,p,p,p)]
    return z

def integer(x):return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def unpack(x):return np.unpackbits(np.frombuffer(x.to_bytes(n*216,"little"),np.uint8),
                                    bitorder="little").view(bool).reshape(n,1728)
def pprod(U,B):
    V=np.zeros((n,216),np.uint8)
    for i,row in enumerate(U):
        ids=np.flatnonzero(row)
        if ids.size:V[i]=np.bitwise_or.reduce(B[ids],axis=0)
    return int.from_bytes(V.tobytes(),"little")
R=[]; Rp=[]; tracks=list(I.combinations(range(3),2)); used=[]
for i,j in tracks:
    used.append((1<<i)|(1<<j))
    A=np.zeros((1728,1728),bool)
    for t,row in enumerate(tri):
        a,b=E[row[i]];c,d=E[row[j]]
        if b==d:continue
        for x,y in I.product(range(4),repeat=2):
            if x==b or y==d or len({a,d,x})!=2 or len({c,b,y})!=2:continue
            u=row.copy();u[i]=E.index((b,x));u[j]=E.index((d,y))
            A[t,u@wt]=1
    R.append(integer(A[rep]));Rp.append(np.packbits(A,axis=1,bitorder="little"))
# Exact antichain with the touched-track mask as the validity key.
# Compare only products on nonempty words; insertion stores its word.
levels=C.defaultdict(dict);q=C.deque();ne=0; inserts=0; maxlen=0
def add(mask,x,w):
    global inserts,maxlen
    s=x.bit_count();b=levels[mask]
    for k,(sk,_,_) in b.items():
        if sk<=s and k&x==k:return
    for k in [k for k,(sk,_,_) in b.items() if s<=sk and k&x==x]:del b[k]
    b[x]=(s,w,len(w));q.append((mask,x,w));inserts+=1;maxlen=max(maxlen,len(w))
for j,x in enumerate(R):add(used[j],x,(j,))
while q and time.monotonic()-t0<95:
    mask,x,w=q.popleft()
    if x not in levels[mask]:continue
    U=unpack(x)
    for j in range(3):
        add(mask|used[j],pprod(U,Rp[j]),w+(j,));ne+=1
print("rung-language fixed point",not q,"extensions",ne,"insertions",inserts,
      "minima by touched mask",{m:len(d) for m,d in levels.items()},
      "maximum insertion length",maxlen,"seconds",round(time.monotonic()-t0,2),flush=True)

h=nx.Graph([(0,1)])
for a,b,c in [(0,2,4),(0,3,5),(1,2,6),(1,3,7),(2,3,8)]:nx.add_path(h,[a,c,b])
nx.add_cycle(h,range(9,14))
spokes=[(v,v+5) for v in range(4,9)];h.add_edges_from(spokes)
s=nx.Graph()
for cy in [(0,1,2),(5,8,9),(3,6,4,7)]:nx.add_cycle(s,cy)
joins=[(0,3),(1,4),(2,5),(6,8),(7,9)];s.add_edges_from(joins)
counts=C.Counter(); failures=[]; minbits=10**8
for name,g,matching in [('H',h,spokes),('TS',s,joins)]:
    for cut in I.combinations(matching,3):
        base=g.copy();base.remove_edges_from(cut)
        if not nx.is_connected(base):continue
        ports=tuple(a for a,b in cut)+tuple(b for a,b in cut)
        z=four(base,ports)
        for l in I.combinations(range(6),3):
            r=tuple(a for a in range(6) if a not in l)
            A=z.transpose(l+r).reshape(1728,1728)[flip]
            # The rung language is invariant under simultaneous wire orders;
            # only the relative permutation of the left and right ports matters.
            for p in range(6):
                back=integer(A[np.ix_(wire[p],rep)].T)
                # If A'[s,t]=A[wire[p,s],t], then the left port formerly at
                # index k is supplied by rung-output wire W[p][k].
                L=tuple(ports[l[W[p].index(k)]] for k in range(3))
                Rport=tuple(ports[k] for k in r)
                for mask,d in levels.items():
                    if any(not(mask>>i&1) and base.has_edge(L[i],Rport[i]) for i in range(3)):
                        counts["invalid"]+=len(d);continue
                    for x,(_,word,_) in d.items():
                        counts["valid"]+=1
                        if x&back:continue
                        counts["empty diagonal"]+=1
                        if len(failures)<30:failures.append((name,cut,L,Rport,word))
print("one tile plus nonempty rung word; antichain tests",dict(counts))
print("first exact four failures",failures[:10])
print("elapsed",round(time.monotonic()-t0,2))
```
