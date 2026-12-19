```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from collections import Counter, deque
from fractions import Fraction as F
from functools import reduce
from math import lcm, gcd
from time import monotonic
import numpy as np
import networkx as nx
from scipy.optimize import linprog

def graph(a,g,r,slots):
    b,p,W,H = 6-a,6+g,(6+g)*r,6+2*g
    V = {(x,y) for x in range(W) for y in range(H+1)}
    e = lambda u,v: tuple(sorted((u,v)))
    E = {e((x,y),((x+1)%W,y)) for x,y in V}
    E.update(e((x,y),(x,y+1)) for x,y in V if y<H)
    rim = ([(x,0) for x in range(b)] + [(b,y) for y in range(a)] +
           [(x,a) for x in range(b,0,-1)] + [(0,y) for y in range(a,0,-1)])
    D = set()
    for t in range(r):
        for j,i in enumerate(slots):
            def f(x,y):
                for _ in range(j):
                    x,y=6-y,x
                return ((p*t+x)%W,y+g)
            V.difference_update(f(x,y) for x in range(1,b) for y in range(1,a))
            E.difference_update(e(f(x,y),f(x+1,y)) for x in range(b) for y in range(1,a))
            E.difference_update(e(f(x,y),f(x,y+1)) for x in range(1,b) for y in range(a))
            D.add(e(f(*rim[i]),f(*rim[i+6])))
    E.update(D)  # Coincident chords in a one-period quotient are one simple edge.
    assert all(u!=v and u in V and v in V for u,v in E)
    G=nx.Graph()
    G.add_nodes_from(sorted(V)); G.add_edges_from(sorted(E))
    assert nx.check_planarity(G)[0]
    return G,p,W

def odd_girth(G):
    best=len(G)+1
    for s in G:
        d={s:0}; q=deque([s])
        while q:
            u=q.popleft()
            if 2*d[u]+1>=best: break
            for v in G[u]:
                if v not in d:
                    d[v]=d[u]+1; q.append(v)
                elif d[v]==d[u]:
                    best=min(best,2*d[u]+1)
    return best if best<=len(G) else None

class Transfer:
    # Each live bit is a ban delivered to an unprocessed endpoint. Non-seam
    # edges span at most five columns; wrap edges deliver their bans across
    # the cut, so this prices the closed graph, not its open strip.
    def __init__(self,G,p,W):
        cut=min(range(p),key=lambda c:sum(x==c for x,y in G))
        self.V=sorted(G,key=lambda v:((v[0]-cut)%W,v[1]))
        self.orbits=sorted({(x%p,y) for x,y in G})
        self.o=[self.orbits.index((x%p,y)) for x,y in self.V]
        self.m=len(self.orbits)
        idx={v:i for i,v in enumerate(self.V)}
        states=[0]; self.layers=[]; self.size=0
        for i,v in enumerate(self.V):
            N=sum(1<<(idx[u]-i-1) for u in G[v] if idx[u]>i)
            nxt={}; z=[]; t=[]; ok=[]
            for s in states:
                u=s>>1
                z.append(nxt.setdefault(u,len(nxt)))
                ok.append(not(s&1))
                t.append(nxt.setdefault(u|N,len(nxt)) if not(s&1) else z[-1])
            self.layers.append((np.array(z,np.int32),np.array(t,np.int32),np.array(ok,bool)))
            self.size+=len(states)
            states=list(nxt)
        assert states==[0]
    def price(self,w):
        dtype=(object if isinstance(w[0],int) and
               len(self.V)*max(map(abs,w))>=2**61 else
               np.int64 if isinstance(w[0],int) else np.float64)
        d=np.zeros(1,dtype=dtype); path=[]
        for i in range(len(self.V)-1,-1,-1):
            z,t,ok=self.layers[i]
            A,B=d[z],d[t]+w[self.o[i]]
            take=ok & (B>=A)
            d=np.where(take,B,A); path.append(take)
        state=0; I=[]
        for i,take in enumerate(reversed(path)):
            z,t,_=self.layers[i]
            if take[state]:
                I.append(i); state=t[state]
            else: state=z[state]
        return d[0],I

def optimize(G,p,W,r):
    T=Transfer(G,p,W); m=T.m
    rows=[tuple(int(i==j) for j in range(m)) for i in range(m)]
    witness=[[T.o.index(i)] for i in range(m)]
    seen=set(rows)
    for it in range(1000):
        res=linprog([-r]*m,A_ub=np.asarray(rows),b_ub=np.ones(len(rows)),
                    bounds=(0,None),method="highs-ds")
        assert res.success,res.message
        val,I=T.price(res.x)
        row=tuple(int(x) for x in np.bincount([T.o[i] for i in I],minlength=m))
        if val<=1+1e-8 or row in seen or it==999: break
        rows.append(row); seen.add(row); witness.append(I)
    # Floating LP only proposes witnesses. Both endpoints below are certified
    # independently of tolerances and of the proposed LP basis.
    rat=lambda v:max(F(0),F(float(v)).limit_denominator(100000))
    w=list(map(rat,res.x))
    den=lcm(*(x.denominator for x in w))
    w=[int(x*den) for x in w]
    div=reduce(gcd,w); w=[x//div for x in w]
    M,I=T.price(w); M=int(M)
    assert sum(w[T.o[i]] for i in I)==M
    lo=F(r*sum(w),M)
    mass=list(map(rat,-res.ineqlin.marginals))
    cover=[F(0)]*m
    for a,row,I in zip(mass,rows,witness):
        if not a: continue
        S={T.V[i] for i in I}
        assert not any(u in S and v in S for u,v in G.edges)
        for j,k in enumerate(row): cover[j]+=k*a
    # Each represented set is mixed equally with its r translates.
    # Singletons at the start repair any rational-reconstruction deficit.
    for j,c in enumerate(cover):
        mass[j]+=max(F(0),r-c)
    hi=sum(mass)
    assert all(sum(x*row[j] for x,row in zip(mass,rows) if x)>=r for j in range(m))
    assert lo<=hi
    ordered=sorted(G)
    mixture=[(str(x),format(sum(1<<ordered.index(T.V[i]) for i in I),"x"))
             for x,I in zip(mass,witness) if x]
    return lo,hi,(T.orbits,w,M,mixture),it,T.size

start=monotonic(); best=None; counts=Counter()
patterns=[(0,1,2,3),(0,3,0,3),(0,)*4,(1,)*4,(2,)*4,(3,)*4,(4,)*4,(5,)*4,
          (0,2,4,0),(1,3,5,1)]
jobs=[(a,g,r,s) for s in patterns for a,g,r in
      [(2,0,2),(3,0,2),(1,0,2),(2,0,1),(3,0,1),(2,1,1),(2,0,3),(3,1,2)]]
for a,g,r,s in jobs:
    if monotonic()-start>215: break
    G,p,W=graph(a,g,r,s); og=odd_girth(G)
    if og!=7:
        counts["odd girth "+str(og)]+=1
        continue
    lo,hi,cert,it,size=optimize(G,p,W,r)
    counts[str(lo) if lo==hi else "interval"]+=1
    key=(a,g,r,s)
    print(key,"n,m",len(G),G.number_of_edges(),"exact bounds",str(lo),str(hi),
          "pricing rounds",it+1,"transfer nodes",size,flush=True)
    if best is None or (lo,-len(G))>(best[0],-best[1]):
        best=(lo,len(G),key,hi,cert)
    if lo>F(5,2): break
print("counts",dict(counts))
if best:
    lo,n,key,hi,(orb,w,M,mix)=best
    print("highest certified lower bound:",key,str(lo),str(hi))
    print("weights by lexicographic one-period vertex:",list(zip(orb,w)),"closed MWIS",M)
    print("upper certificate (mass, hex set in lexicographic full vertex order); average each over translates:",mix)
```
