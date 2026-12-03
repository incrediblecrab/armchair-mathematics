```python
import itertools as it
import time
from collections import Counter

import networkx as nx
import numpy as np
from pysat.solvers import Cadical153

# At 190 blue edges the red rank budget is attained. Every red cell
# swaps its two incoming ranks and adds one to each, with no excess.
# Thus endpoint ranks propagate exactly from BOTH the diagonal and the
# outer boundary. Use this equality, rather than a bounded order DFS.
start = time.monotonic()
cores = [
    [(0,3),(0,4),(0,5),(0,6),(1,3),(1,5),(1,7),(2,3),(2,4),(2,8),(4,7),(5,8),(6,7),(6,8)],
    [(0,4),(0,5),(0,6),(0,7),(1,4),(1,6),(1,8),(2,4),(2,5),(2,9),(3,4),(3,8),(3,9),(5,8),(6,9),(7,8),(7,9)],
    [(0,3),(0,4),(0,5),(1,3),(1,4),(1,6),(2,3),(2,6),(2,7),(4,7),(5,6),(5,7)]]

def comp(n,k):
    for cuts in it.combinations(range(1,n), k-1):
        yield tuple(b-a for a,b in zip((0,)+cuts,cuts+(n,)))

def catalogue(es):
    g=nx.Graph(es); s=len(g)
    adj=nx.to_numpy_array(g,nodelist=range(s),dtype=np.int16)
    qs=list(nx.find_cliques(nx.complement(g)))
    aut=[tuple(f[i] for i in range(s)) for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    seen=set();rows=set()
    for u,v in es:
        if tuple(sorted((u,v))) in seen:continue
        seen.update(tuple(sorted((f[u],f[v]))) for f in aut)
        A,B=tuple(sorted(g[u])),tuple(sorted(g[v]))
        T=tuple(sorted(set(g)-set(A)-set(B)))
        if not 1<=len(T)<=2:continue
        wb=np.array(list(comp(13,len(B))),np.int16)
        weights=np.zeros((len(wb),s),np.int16);weights[:,B]=wb
        for a,t in it.product(comp(13,len(A)),comp(6,len(T))):
            weights[:,A],weights[:,T]=a,t
            d=weights@adj
            ok=((weights*d).sum(1)==380)&(d.max(1)<=13)
            for q in qs:ok&=weights[:,q].sum(1)<=13
            for w in weights[ok].tolist():
                rows.add(min(tuple(w[j] for j in f) for f in aut))
    return sorted(rows)

def ranks(p,es):
    es={tuple(sorted(q)) for q in es};n=len(p)
    blue={(i,j) for i,j in it.combinations(range(n),2) if tuple(sorted((p[i],p[j]))) in es}
    L,R={},{}
    for d in range(n):
        for i in range(n-d):
            j=i+d
            if not d:L[i,j]=R[i,j]=1;continue
            x,y=R[i,j-1],L[i+1,j]
            L[i,j],R[i,j]=(y,x) if (i,j) in blue else (max(y,x+1),max(x,y+1))
    return max(L.values()),max(R.values()),blue

class Model:
    def __init__(self,n,k,es,s):
        self.sol=Cadical153()
        self.nv=1
        self.sol.add_clause([1])
        self.n=n;self.s=s
        self.x=[[self.v() for _ in range(s)] for _ in range(n)]
        for row in self.x:
            self.add(row)
            for a,b in it.combinations(row,2):self.add([-a,-b])
        self.sorts=[self.sort([row[t] for row in self.x]) for t in range(s)]
        es={tuple(sorted(e)) for e in es}
        self.edge={}
        for i,j in it.combinations(range(n),2):
            # L[0,h]=h+1 for h<k forces the entire high-start
            # traversal on [0,h], and reflection forces its suffix mate.
            b=-1 if i+j<=k-1 or 2*n-2-i-j<=k-1 else self.v()
            self.edge[i,j]=b
            for t in range(s):
                nb=[u for u in range(s) if tuple(sorted((t,u))) in es]
                self.add([-self.x[i][t],-b]+[self.x[j][u] for u in nb])
                for u in nb:self.add([-self.x[i][t],-self.x[j][u],b])
        self.lr={}
        def rank(i,j,h,side):
            if h<=1:return 1
            if h>min(k,j-i+1):return -1
            if (side==0 and i==0) or (side==1 and j==n-1):return 1
            key=(i,j,h,side)
            if key not in self.lr:self.lr[key]=self.v()
            return self.lr[key]
        for gap in range(1,n):
            for i in range(n-gap):
                j=i+gap;b=self.edge[i,j]
                for h in range(2,min(k+1,gap+1)+1):
                    l=rank(i,j,h,0);r=rank(i,j,h,1)
                    x=rank(i,j-1,h,1);y=rank(i+1,j,h,0)
                    self.add([-y,l]);self.add([-x,r])
                    self.add([-b,-l,y]);self.add([-b,-r,x])
                    for out,z in [(l,rank(i,j-1,h-1,1)),(r,rank(i+1,j,h-1,0))]:
                        self.add([b,-out,z]);self.add([b,out,-z])
                    for side,out in [(0,l),(1,r)]:
                        self.add([-out,rank(i,j,h-1,side)])
        # Prefix/suffix triangular red constraints also imply both ends'
        # innermost complete forced red blocks lie in maximal red cliques.
        g=nx.Graph();g.add_nodes_from(range(s));g.add_edges_from(es)
        qs=list(nx.find_cliques(nx.complement(g)))
        size=(k+1)//2
        for positions in (range(size),range(n-size,n)):
            choice=[self.v() for _ in qs];self.add(choice)
            for p,q in zip(choice,qs):
                for i in positions:
                    for t in set(range(s))-set(q):self.add([-p,-self.x[i][t]])
        # Full reversal exchanges the path orientations. Only break the
        # first/last class tie, leaving equal endpoint labels unrestricted.
        for a in range(s):
            for b in range(a):self.add([-self.x[0][a],-self.x[-1][b]])
    def v(self):
        self.nv+=1
        return self.nv
    def add(self,c):
        if 1 in c:return
        z=set(c)-{-1}
        if not any(-a in z for a in z):self.sol.add_clause(sorted(z))
    def sort(self,row):
        # Descending insertion-sort thresholds, full equivalences.
        out=[]
        for a in row:
            nxt=[]
            for j in range(len(out)+1):
                prev=out[j] if j<len(out) else -1
                above=out[j-1] if j else 1
                v=self.v()
                self.add([-prev,v]);self.add([-a,-above,v])
                self.add([-v,prev,a]);self.add([-v,prev,above]);nxt.append(v)
            out=nxt
        return out
    def assume(self,w):
        return [lit for col,k in zip(self.sorts,w) for lit in
                ((col[k-1],) if k==len(col) else (-col[k],) if k==0 else (col[k-1],-col[k]))]
    def limited(self,w,conf):
        self.sol.conf_budget(conf)
        return self.sol.solve_limited(assumptions=self.assume(w))
    def word(self):
        pos=set(self.sol.get_model())
        return tuple(next(t for t,x in enumerate(row) if x in pos) for row in self.x)

# Independent small full-order checks; only equality-density instances
# qualify for this encoding.
checked=Counter()
for n,k,w in [(6,3,(2,2,1,1)),(7,3,(2,2,2,1)),(7,4,(3,1,1,2)),(8,4,(2,2,2,2))]:
    need= n*(n-1)//2 - sum(min(i,k-1) for i in range(n))
    allwords=None
    for bits in range(64):
        es=[p for j,p in enumerate(it.combinations(range(4),2)) if bits>>j&1]
        if sum(w[i]*w[j] for i,j in es)!=need:continue
        if allwords is None:
            allwords=set(it.permutations([i for i,t in enumerate(w) for _ in range(t)]))
        ref=any(max(ranks(p,es)[:2])<=k for p in allwords)
        m=Model(n,k,es,4)
        assert m.limited(w,100000) is ref,(n,k,w,bits,ref)
        m.sol.delete();checked[ref]+=1
print("equality encoding vs independent exact order enumeration",dict(checked),flush=True)

models=[];todo=[]
for cid,es in enumerate(cores):
    rows=catalogue(es)
    assert len(rows)==(38,277,4)[cid]
    s=len(rows[0]);m=Model(32,13,es,s);models.append(m)
    for j,w in enumerate(sorted(rows,key=lambda w:(-max(w),w))):todo.append((j,cid,w))
    print("core",cid+1,"zero-slack profiles",len(rows),"SAT vars",m.nv,
          "clauses",m.sol.nof_clauses(),flush=True)
todo.sort()
excluded=set();hit=False;seen=set()
for conf in (150,1000,8000,40000,250000):
    statuses=Counter()
    for j,cid,w in todo:
        if (cid,w) in excluded:continue
        if time.monotonic()-start>248 or hit:break
        m=models[cid];ok=m.limited(w,conf)
        statuses[ok]+=1;seen.add((cid,w))
        if ok is False:
            excluded.add((cid,w))
        elif ok is True:
            p=m.word();l,r,blue=ranks(p,cores[cid])
            assert tuple(p.count(i) for i in range(len(w)))==w
            triangles=sum((i,j) in blue and (i,h) in blue and (j,h) in blue
                          for i,j,h in it.combinations(range(32),3))
            deg=[sum(i in e for e in blue) for i in range(32)]
            marked=next(e for e in sorted(blue) if all(deg[i]==13 for i in e))
            mask=sum(1<<j for j,e in enumerate(it.combinations(range(32),2)) if e in blue)
            print("COUNTEREXAMPLE mask",hex(mask),"ranks",l,r,"triangles",triangles,
                  "/ 4960","blue edges",len(blue),"mark",marked,"class word",p,flush=True)
            assert triangles==0 and len(blue)==190 and max(l,r)<=13
            hit=True
    print("conflicts/call",conf,"pass",dict(statuses),"distinct excluded",len(excluded),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>248 or hit or len(excluded)==len(todo):break
for m in models:m.sol.delete()
print("zero-slack profiles excluded per core",sorted(Counter(c+1 for c,w in excluded).items()),
      "out of (38,277,4); distinct attempted",len(seen),"hit",hit,flush=True)
```
