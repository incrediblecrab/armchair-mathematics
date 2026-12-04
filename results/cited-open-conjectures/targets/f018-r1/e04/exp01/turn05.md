```python
from functools import cache
from itertools import combinations
from collections import Counter, defaultdict
from math import prod
import sympy as sp

@cache
def tris(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(x for x in ((a,k),(k,b)) if x[1]-x[0]>1)))
                 for k in range(a+1,b) for L in tris(a,k) for R in tris(k,b))
def canon(T,N):
    return min(tuple(sorted(tuple(sorted(((a*s+k)%N,(b*s+k)%N))) for a,b in T))
               for s in (-1,1) for k in range(N))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
def setup(T):
    n=len(T);N=n+3;B=sp.zeros(n);nodes=[]
    boundary={(0,N-1)}|{(i,i+1) for i in range(N-1)}
    for a,b,c in combinations(range(N),3):
        F=((a,b),(b,c),(a,c))
        if not all(x in T or x in boundary for x in F): continue
        nodes.append(tuple(T.index(x) for x in F if x in T))
        for x,y in zip(F,F[1:]+F[:1]):
            if x in T and y in T:
                i,j=T.index(x),T.index(y);B[i,j]+=1;B[j,i]-=1
    I=B.inv();V=[tuple(map(int,I[:,j])) for j in range(n)]
    allpaths={}
    # A nonempty edge set in the dual tree is a path iff it has exactly two odd nodes.
    for m in range(1,1<<n):
        deg=[sum(m>>i&1 for i in nd) for nd in nodes]
        if deg.count(1)==2 and max(deg)<=2: allpaths[m]=1<<m
    U=tris(0,N-1)
    masks={x:sum(1<<i for i,y in enumerate(T) if cross(x,y)) for A in U for x in A}
    segments={x:sum(val for m,val in allpaths.items() if m&p==m) for x,p in masks.items()}
    systems=[]
    for A in U:
        h=0
        for x in A: h|=segments[x]
        systems.append(h)
    return nodes,V,allpaths,U,systems

# Remove one dual vertex (the root). At every other vertex assign opposite
# incidence signs to any two edges used consecutively. Its row then sees
# only path endpoints. The n resulting rows are unimodular by leaf removal.
def transform(nodes,segments,V):
    n=len(V);bad=[]
    pairs=[[(a,b) for a,b in combinations(nd,2) if (1<<a|1<<b) in segments] for nd in nodes]
    for k,nd in enumerate(nodes):
        if len(nd)==3 and len(pairs[k])==3: bad.append(k)
    if len(bad)>1: return None
    root=bad[0] if bad else 0
    A=[]
    for k,nd in enumerate(nodes):
        if k==root: continue
        for mask in range(1<<len(nd)):
            sg={e:(-1 if mask>>i&1 else 1) for i,e in enumerate(nd)}
            if all(sg[a]!=sg[b] for a,b in pairs[k]): break
        else: raise AssertionError
        A.append(tuple(sg.get(i,0) for i in range(n)))
    cols={}
    for m in segments:
        f=tuple(sum(r[i] for i in range(n) if m>>i&1) for r in A)
        ep=tuple((i,t) for i,t in enumerate(f) if t)
        assert 1<=len(ep)<=2 and all(abs(t)==1 for i,t in ep)
        cols[m]=ep
    W=[tuple(sum(a*b for a,b in zip(r,v)) for r in A) for v in V]
    return cols,W

# C separates off a union of components without halfedges. In the actual
# signed multigraph every non-root vertex has even degree. In an Euler
# component a balanced signing exists precisely when the number of links
# with equal endpoint signs is even (transport a signing around an Euler tour).
# Its parity is sum_C w mod 2; components with halfedges may break the tour
# at the root. Hence a cut witnessing a nonsplit exists iff 2w is generated
# on the two sides with no halfedge on C and sum_C w odd.
def cutcert(cols,W):
    n=len(W);bad=[set() for _ in W]
    for C in range(1,1<<n):
        js=[j for j,w in enumerate(W) if sum(w[i] for i in range(n) if C>>i&1)%2]
        if not js: continue
        adj=[[] for _ in range(n)];half=set();avail=0
        for m,ep in cols.items():
            i,s=ep[0]
            if len(ep)==1:
                if C>>i&1: continue
                half.add(i)
            else:
                k,t=ep[1]
                if (C>>i^C>>k)&1: continue
                adj[i].append((k,-s*t));adj[k].append((i,-s*t))
            avail|=1<<m
        # The integer lattice of a connected signed incidence matrix:
        # halfedge -> all Z^k; unbalanced -> even total; balanced -> one
        # signed conservation equation. This follows by eliminating a tree.
        sg={}
        for i in range(n):
            if i in sg: continue
            sg[i]=1;cc=[i];unbalanced=False
            for u in cc:
                for v,s in adj[u]:
                    if v not in sg: sg[v]=sg[u]*s;cc.append(v)
                    elif sg[v]!=sg[u]*s: unbalanced=True
            if not unbalanced and not any(u in half for u in cc):
                js=[j for j in js if not sum(sg[u]*W[j][u] for u in cc)]
            if not js: break
        for j in js: bad[j].add(avail)
    return bad

for n in (4,6):
    N=n+3
    reps=sorted(t for t in tris(0,N-1) if t==canon(t,N))
    totals=Counter();bi=0
    for T in reps:
        nodes,V,allpaths,U,H=setup(T)
        if not any(len(nd)==3 for nd in nodes): continue
        counts=Counter(H);badcnt=[0]*n;doub=0
        cutlists=[set() for _ in range(n)]
        for h,num in counts.items():
            segments={m for m in allpaths if h>>m&1}
            fc=transform(nodes,segments,V)
            if fc is None:
                doub+=num;continue
            bad=cutcert(*fc)
            for j,cc in enumerate(bad):
                if cc: badcnt[j]+=num
                cutlists[j].update(cc)
        maxima=[{a for a in cc if not any(a!=b and a&b==a for b in cc)} for cc in cutlists]
        print('A',n,'branch orbit',bi,'T',T,'two-full targets',doub,
              'nonsplit host counts by direction',badcnt,
              'maximal obstructing restricted systems by direction',[len(cc) for cc in maxima],
              'max cut column count',max((h.bit_count() for cc in maxima for h in cc),default=0),
              flush=True)
        for key,val in [('split',(len(U)-doub)*n-sum(badcnt)),('nonsplit',sum(badcnt)),('two-full',n*doub)]:
            totals[key]+=val
        if n==4: assert badcnt==[4,3,3,3]
        bi+=1
    print('branching totals, orbit representatives times labeled targets and directions:',n,dict(totals),flush=True)
```
