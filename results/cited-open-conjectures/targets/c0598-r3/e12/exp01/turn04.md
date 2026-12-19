```python
from itertools import combinations, product
from collections import Counter
import time
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# In both b=6 cells each A anchor has exactly one outside neighbor, its
# private representative. If a witness missing a,b contains another A
# representative p_i, then a-b-i-p_i-v-w is induced, using two steps
# around the hole. Hence every witness misses *all* of A. We need just
# six holes (not necessarily distinct), one for each B anchor, in one U.

def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m-=z

def p6(g):
    def rec(p,avail):
        if len(p)==6:
            if p[0]<p[-1]: yield p
        else:
            v=p[-1]
            for w in bits(avail&g[v]):
                yield from rec(p+(w,),avail&~g[v])
    for v in range(len(g)):
        yield from rec((v,),((1<<len(g))-1)^(1<<v))

def game(g,k):
    n=len(g); allv=(1<<n)-1
    nb=[m|1<<i for i,m in enumerate(g)]
    look=np.zeros(((n+7)//8,256),dtype=np.uint32)
    for j,row in enumerate(look):
        for m in range(1,256):
            i=8*j+(m&-m).bit_length()-1
            row[m]=row[m&(m-1)]|(nb[i] if i<n else 0)
    ns=np.array(nb,dtype=np.uint32)
    covered=np.zeros((n,)*k,dtype=np.uint32)
    for i in range(k):
        shape=[1]*k;shape[i]=n
        covered|=ns.reshape(shape)
    T=covered^allv
    while T.min():
        V=np.zeros_like(T)
        for j,row in enumerate(look):
            V|=row[(T>>(8*j))&255]
        for dim in range(k):
            V=np.moveaxis(V,dim,0)
            V=np.stack([np.bitwise_and.reduce(V[list(bits(m))],axis=0) for m in nb])
            V=np.moveaxis(V,0,dim)
        T1=T&V
        if np.array_equal(T,T1):return False,T
        T=T1
    return True,T

def run(a,F,limit):
    start=time.monotonic(); deadline=start+limit
    n=24; d=a+6; O=range(d,n); A=range(a); B=range(a,d)
    V=IDPool(); s=Solver(name="g4")
    fixed={}; edges={}
    for u,v in combinations(range(n),2):
        x=V.id();edges[u,v]=x
        if v<d:
            val=(u<a<=v) or (u>=a and F.has_edge(u-a,v-a))
        elif u<d:
            if v<2*d:val=(v==d+u)
            elif u<a:val=False
            else:continue
        else:continue
        fixed[x]=val;s.add_clause([x if val else -x])
    def E(u,v):return edges[tuple(sorted((u,v)))]
    def add(c):
        c=[l for l in c if abs(l) not in fixed or fixed[abs(l)]==(l>0)]
        if not any(abs(l) in fixed for l in c):s.add_clause(c)
    def atmost(ls,k):
        if k<0:s.add_clause([])
        elif len(ls)>k:
            for c in CardEnc.atmost(ls,k,vpool=V,encoding=EncType.seqcounter).clauses:s.add_clause(c)
    for v in range(n):
        ls=[E(v,w) for w in range(n) if w!=v]
        atmost([x for x in ls if x not in fixed],7-sum(fixed.get(x,False) for x in ls))
    for w in range(2*d,n):add([E(i,w) for i in B])
    # Extras can be permuted, so sort their root incidence masks.
    for u in range(2*d,n-1):
        prefix=[]
        for i in reversed(B):
            x,y=E(i,u),E(i,u+1)
            s.add_clause(prefix+[-x,y])
            q=V.id()
            s.add_clause([-q,x,y]);s.add_clause([-q,-x,-y])
            prefix=prefix+[q]
    def blockpath(p):
        add([(-1 if j==i+1 else 1)*E(p[i],p[j]) for i,j in combinations(range(6),2)])
    # Seed all induced-path clauses having at most one non-fixed path edge.
    yes=[0]*n;maybe=[0]*n
    for (u,v),x in edges.items():
        target=yes if fixed.get(x)==True else maybe if x not in fixed else None
        if target is not None:target[u]|=1<<v;target[v]|=1<<u
    def seed(p,free,unused):
        if len(p)==6:
            if p[0]<p[-1]:blockpath(p)
            return
        u=p[-1]
        for v in bits(free&(yes[u]|(maybe[u] if unused else 0))):
            seed(p+(v,),free&~(yes[u]|1<<v),unused and bool(yes[u]>>v&1))
    for v in range(n):seed((v,),((1<<n)-1)^(1<<v),True)
    marks={}; nbr={}
    for b in B:
        allowed=[u for u in range(d+a,n) if u!=d+b]
        M=marks[b]={u:V.id() for u in allowed}
        for u in allowed:add([-M[u],-E(b,u)])
        s.add_clause(list(M.values()))
        atmost(list(M.values()),6)
        for u in allowed:
            N=nbr[b,u]={}
            for v in allowed:
                if u==v:continue
                z=V.id();N[v]=z;x=E(u,v)
                s.add_clause([-z,M[v]]);s.add_clause([-z,x]);s.add_clause([z,-M[v],-x])
            for v in N:s.add_clause([-M[u]]+[z for w,z in N.items() if w!=v])
    stat=Counter()
    while time.monotonic()<deadline:
        s.conf_budget(1500)
        ans=s.solve_limited()
        if ans is None:continue
        if not ans:
            s.delete();return 'UNSAT',dict(stat)
        stat['models']+=1; model=s.get_model()
        g=[0]*n
        for (u,v),x in edges.items():
            if model[x-1]>0:g[u]|=1<<v;g[v]|=1<<u
        bad=False
        for ix,p in enumerate(p6(g)):
            blockpath(p);stat['path clauses']+=1;bad=True
            if ix==349:break
        chosen={}
        for b,M in marks.items():
            I=chosen[b]=[u for u,m in M.items() if model[m-1]>0]
            for u in I:
                K=[v for v in I if g[u]>>v&1]
                if all(g[v]>>w&1 for v,w in combinations(K,2)):
                    # A marked vertex must not be simplicial in the selection.
                    s.add_clause([-M[u]]+[z for w,z in nbr[b,u].items() if w not in K]
                                 +[-E(v,w) for v,w in combinations(K,2)])
                    stat['clique cuts']+=1;bad=True
        root=chosen[a][0]; reach=1<<root; old=0; outside=((1<<n)-1)^((1<<d)-1)
        while old!=reach:
            old=reach
            for u in bits(old):reach|=g[u]&outside
        cross=[E(u,v) for u in bits(reach) for v in bits(outside^reach)]
        for b,I in chosen.items():
            for u in I:
                if not (reach>>u&1):
                    s.add_clause([-marks[a][root],-marks[b][u]]+cross)
                    stat['component cuts']+=1;bad=True
        if not bad:
            assert not list(p6(g))
            G=nx.Graph();G.add_nodes_from(range(n))
            G.add_edges_from((u,v) for (u,v),x in edges.items() if model[x-1]>0)
            assert all(not nx.is_chordal(G.subgraph([u for u in bits(reach) if not(g[b]>>u&1)]))
                       for b in B)
            print("completion",a,nx.to_graph6_bytes(F,header=False).strip(),
                  "adjacency",g,"common U",list(bits(reach)),"marked subsets",chosen,flush=True)
            for k in (1,2,3):
                win,T=game(g,k)
                if win:print("exact cop number",k,flush=True);break
            else:
                print("three-cop evasion relation (lexicographic nondecreasing triples):",
                      [int(T[i,j,l]) for i in range(n) for j in range(i,n) for l in range(j,n)])
            s.delete();return 'completion (root minimality not assumed)',dict(stat)
    s.delete();return 'unresolved',dict(stat)

atlas=nx.graph_atlas_g()
for a in (3,2):
    Fs=[f for f in atlas if len(f)==6 and max(dict(f.degree()).values())<=6-a
        and 2*f.number_of_edges()<=8*(a+6)-12*a-24]
    Fs.sort(key=lambda f:(-len(f.edges),nx.to_graph6_bytes(f,header=False)))
    # Cover dense, sparse, and intermediate fixed shore graphs without
    # silently counting a conflict-budget interruption as an exclusion.
    ids=list(dict.fromkeys([0,len(Fs)-1,len(Fs)//2,1,2,3,4,5,6,7]))
    for j in ids:
        f=Fs[j];print("case",a,6,j,"of",len(Fs),nx.to_graph6_bytes(f,header=False).strip(),
                      run(a,f,12),flush=True)
```
