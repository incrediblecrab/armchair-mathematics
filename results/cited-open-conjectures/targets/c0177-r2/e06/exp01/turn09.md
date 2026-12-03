```python
import time
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Contract a perfect matching of the SKELETON. Each resulting four-port
# block contains two independently chosen real lobes. The matching seam
# is unrestricted. A witness now blocks choices of PAIRS of lobe tables.
roots=list(dict.fromkeys([
 ("IQ`H_^?KG",9),("GRou?[",0),("M@C]?M?gJ??HOGA@_",2),
 ("MH?U?\\?EL??`_GA@_",6),("Gr`H_[",0),("MR`H_^????_B?K?B_",0),
 ("IB`H_^?gG",1),("MB_}??@?WE?Fg?Q?_",1),("MX`?_cK?{?G@B??B_",12),
 ("MHC]?K?gK@?HOGA@_",10),("IRoI@MADG",0),("GRou?[",4),
 ("MRo}?C@?GA?B?K?B_",4),("IR`H_Z??w",0),("MX`G_c??y?@D_A@G_",8),
 ("IwC]?Wo?w",8),("IR`H_Z??w",8),("Kp@H_]?AI_?F",1),
 ("KGC]?Z?gH_?X",1),("M@?]?\\?gK?K@E??I_",12)]))
R=(1,1,2,3)
P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
   for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
E=np.array([[all(a+b>=r for a,b,r in zip(x,y,R)) for y in P] for x in P],np.uint8)
def local(code,v):
    h=nx.from_graph6_bytes(code.encode());ports=sorted(h[v]);h.remove_node(v)
    assert nx.is_connected(h) and not any(h.has_edge(a,b) for a,b in combinations(ports,2))
    order=sorted(h); D=dict(nx.all_pairs_shortest_path_length(h));col={};tab=np.zeros((17,17,17),bool)
    # Highest short-distance interaction first. Vertex colours, not profiles,
    # are recursively assigned; only complete proper packings enter the table.
    order.sort(key=lambda u:(-sum(1 for d in D[u].values() if d<=2),u))
    earlier={u:[(w,D[u][w]) for w in order[:j] if D[u][w]<=3] for j,u in enumerate(order)}
    def rec(j):
        if j==len(order):
            row=[]
            for p in ports:
                a=min([2]+[D[p][w] for w in order if col[w]==2])
                b=min([3]+[D[p][w] for w in order if col[w]==3])
                row.append(P.index((int(col[p]!=0),int(col[p]!=1),a,b)))
            tab[tuple(row)]=1
            return
        u=order[j]
        for c,r in enumerate(R):
            if all(col[w]!=c or d>r for w,d in earlier[u]):
                col[u]=c;rec(j+1);del col[u]
    rec(0)
    return tab

def bits(a):
    return int.from_bytes(np.packbits(a.ravel(),bitorder="little").tobytes(),"little")
def minima(items):
    keep=[]
    for t in sorted(items,key=lambda u:(u.bit_count(),u)):
        if not any((t&u)==u for u in keep):keep.append(t)
    return keep
arrays={};origin={}
for code,v in roots:
    x=local(code,v)
    for p in permutations(range(3)):
        y=x.transpose(p);b=bits(y)
        arrays[b]=y;origin[b]=(code,v,p)
ts=minima(arrays);X=np.stack([arrays[t] for t in ts]);N=len(X)
print("pilot minimal labelled three-port tables",N,flush=True)
assert N==56

def complementary(q):return tuple(r-a for r,a in zip(R,q))
def swap(q):return q[1],q[0],q[2],q[3]
def accepts(q):return np.array([all(a>=b for a,b in zip(p,q)) for p in P])
def pair_tables(Q):
    # At every vertex the axis order is (incoming cycle edge, outgoing
    # cycle edge, matching). A directed cycle edge of label i has contract
    # Q[i] at its tail and R-Q[i] at its head.
    k=len(Q)
    H=np.zeros((N,k*k,17),np.uint8)
    for i,j in product(range(k),repeat=2):
        a,b=accepts(complementary(Q[i])),accepts(Q[j])
        H[:,k*i+j]=X[:,a][:,:,b].any(axis=(1,2))
    L=(H@E>0).astype(np.uint8)
    mats={};where={}
    for i in range(N):
        ys=(L[i]@H.transpose(0,2,1))>0
        for j,y in enumerate(ys):
            b=bits(y)
            if b not in mats:mats[b]=y.ravel().copy();where[b]=(i,j)
    mini=minima(mats)
    assert all(any((u&t)==u for u in mini) for t in mats)
    print("cycle labels",Q,"distinct four-port pair tables",len(mats),
          "minimal",len(mini),"sizes",dict(Counter(t.bit_count() for t in mini)),flush=True)
    return np.stack([mats[t] for t in mini]),[where[t] for t in mini]

tests=[("K4",nx.complete_graph(4),[(0,1,2,3)]),
       ("prism",nx.circular_ladder_graph(3),[(0,1,2),(3,4,5)]),
       ("Petersen",nx.petersen_graph(),[(0,1,2,3,4),(5,7,9,6,8)])]
def wiring(g,cycles):
    pred={};succ={};ei={}
    for cyc in cycles:
        for i,u in enumerate(cyc):
            v=cyc[(i+1)%len(cyc)]
            assert g.has_edge(u,v)
            pred[v]=u;succ[u]=v;ei[u,v]=len(ei)
    matching=sorted((min(u,v),max(u,v)) for u,v in g.edges if (u,v) not in ei and (v,u) not in ei)
    assert sorted(u for e in matching for u in e)==list(range(len(g)))
    return pred,succ,ei,matching
def intact(g,cycles,selection):
    pred,succ,ei,matching=wiring(g,cycles);G=nx.Graph();port={};desc=[]
    for (u,v),(i,j) in zip(matching,selection):
        for a,b,l in [(u,v,i),(v,u,j)]:
            code,root,perm=origin[ts[l]]
            h=nx.from_graph6_bytes(code.encode());pp=sorted(h[root]);h.remove_node(root)
            G.add_edges_from(((a,x),(a,y)) for x,y in h.edges)
            for w,s in zip((pred[a],succ[a],b),perm):port[a,w]=(a,pp[s])
            desc.append((a,code,root,tuple(pp[s] for s in perm)))
    for u,v in g.edges:G.add_edge(port[u,v],port[v,u])
    G=nx.convert_node_labels_to_integers(G,ordering="sorted")
    assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
    D=dict(nx.all_pairs_shortest_path_length(G))
    def var(v,c):return 4*v+c+1
    with Solver(name="g4") as sol:
        for v in G:
            sol.add_clause([var(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):sol.add_clause([-var(v,a),-var(v,b)])
        for u,v in combinations(G,2):
            for c,r in enumerate(R):
                if D[u][v]<=r:sol.add_clause([-var(u,c),-var(v,c)])
        if not sol.solve():
            print("UNRESTRICTED NEGATIVE; graph6",nx.to_graph6_bytes(G,header=False).strip().decode(),
                  "lobe descriptions",sorted(desc),flush=True)
            return False
        m=set(sol.get_model())
    c=[next(t for t in range(4) if var(v,t) in m) for v in range(len(G))]
    md=[min((D[u][v] for u,v in combinations(G,2) if c[u]==c[v]==t),default=10000) for t in range(4)]
    assert all(a>b for a,b in zip(md,R))
    return len(G),md

def cover(name,g,cycles,Q,Y,reps,limit):
    k=len(Q);T=len(Y);pred,succ,ei,match=wiring(g,cycles);n=len(match)
    # Every cycle-edge labelling is a potential witness box. At a matching
    # pair its four labels specify exactly which minimal pair tables admit it.
    allids=np.arange(k**len(ei),dtype=np.int32)
    pos=[]
    for u,v in match:
        obs=[ei[pred[u],u],ei[u,succ[u]],ei[pred[v],v],ei[v,succ[v]]]
        a=np.zeros(len(allids),np.uint16)
        for j in obs:a=a*k+((allids//k**j)%k).astype(np.uint16)
        pos.append(a.astype(np.uint8) if k**4<=256 else a)
    if T==1 and not Y.any():
        w=intact(g,cycles,[reps[0]]*n)
        print(name,"empty restricted block; unrestricted",w,flush=True);return
    support=Y.sum(axis=0);score=np.zeros(len(allids),np.float64)
    for a in pos:score+=np.log(np.maximum(support[a],0.001)/T)
    priority=np.argsort(-score,kind="stable")
    # Use one-hot type variables and precompiled support implications,
    # rather than learning the local finite domains one model at a time.
    deadline=time.monotonic()+limit
    with Solver(name="g4") as s:
        top=n*T;atoms=[];sels=[]
        for z in range(n):
            sel=list(range(z*T+1,(z+1)*T+1));sels.append(sel)
            cs=CardEnc.equals(sel,bound=1,top_id=top,encoding=EncType.seqcounter)
            top=max(top,cs.nv);s.append_formula(cs.clauses)
            cache={};aa=[]
            for j in range(k**4):
                t=bits(Y[:,j])
                if t not in cache:
                    if t==(1<<T)-1:cache[t]=0
                    else:
                        top+=1;cache[t]=top
                        # If the chosen type admits j, its box atom is true.
                        s.add_clause([top]+[v for i,v in enumerate(sel) if not (t>>i)&1])
                aa.append(cache[t])
            atoms.append(aa)
        boxes=0;direct=0
        def block(i):
            nonlocal boxes
            s.add_clause([-a for z in range(n) if (a:=atoms[z][int(pos[z][i])])])
            boxes+=1
        # The complete 2-label problem needs at most 1024 clauses.
        if len(allids)<=4096:
            for i in range(len(allids)):block(i)
        while time.monotonic()<deadline:
            if not s.solve():
                print(name,"EXHAUSTED:",N**len(g),"original minimal labelled choices;",
                      T,"pair types,",boxes,"witness boxes,",direct,"master models",flush=True)
                return
            m=set(s.get_model());choice=[next(i for i,v in enumerate(z) if v in m) for z in sels]
            good=np.ones(len(allids),bool)
            for z,c in enumerate(choice):good&=Y[c,pos[z]]
            direct+=1
            if not good.any():
                selection=[reps[c] for c in choice]
                w=intact(g,cycles,selection)
                print(name,"restricted incompatible; unrestricted intact result",w,
                      "matching-pair type indices",selection,flush=True)
                return
            # Add several genuinely different compatible boxes while the
            # same concrete witness query is in memory.
            avail=priority[good[priority]]
            ix=np.linspace(0,len(avail)-1,min(12,len(avail)),dtype=int)
            for j in ix:block(int(avail[j]))
        print(name,"budget",boxes,"boxes",direct,"master models; not exhausted",flush=True)

for q,bidir in [((0,1,1,2),False),((0,1,1,2),True),
                ((0,1,0,2),True),((0,1,2,2),True)]:
    Q=list(dict.fromkeys([q,swap(q)]+([complementary(q),complementary(swap(q))] if bidir else [])))
    Y,reps=pair_tables(Q)
    for name,g,cycs in tests:cover(name,g,cycs,Q,Y,reps,12)
```
