```python
import itertools as it
import time
from collections import Counter
from functools import lru_cache

import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Exhaust the previously unfinished five-unit skeleton with the largest
# fraction of restricted-palette failures. One unrestricted coloring can
# certify many profiles: keep its colors outside an independent terminal
# set, and allow each terminal in the set to choose any of the 35 words.
start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
U=(1,3,6,10,11)
N=tuple(i for i in range(30) if i not in U)
inc=[[(b,ix[tuple(sorted((a,b)))]) for b in sorted(G[a])] for a in range(12)]
def holes(path):
    a,b=path[0],path[-1]
    if len(path)>=3 and a in G[b]:
        if path[1]<b:
            yield tuple(sorted(ix[tuple(sorted(e))] for e in zip(path,path[1:]+path[:1])))
        return
    for z in G[b]:
        if z>a and z not in path and all(z not in G[j] for j in path[1:-1]):
            yield from holes(path+[z])
s=Solver(name="cadical195"); s.add_clause([1]); top=1
def new():
    global top
    top+=1
    return top
def add(*a):
    if 1 not in a:
        s.add_clause([int(x) for x in a if x!=-1])
q={i:(new(),new()) for i in N}
for a,b in q.values(): add(a,-b)
def ge(i,x):
    if i in U: return 1 if x<=4 else -1
    return 1 if x<=1 else -1 if x>3 else q[i][x-2]
@lru_cache(None)
def conj0(t):
    if not t: return 1
    if len(t)==1: return t[0]
    z=new()
    for a in t: add(-z,a)
    add(z,*[-a for a in t])
    return z
def conj(t):
    t=frozenset(t)
    if -1 in t or any(-i in t for i in t): return -1
    return conj0(tuple(sorted(t-{1})))
def disj(t): return -conj(-i for i in t)
@lru_cache(None)
def le(ts,r):
    if r<0: return -1
    if r>=2*len(ts): return 1
    if len(ts)==1:
        t=ts[0]
        return -ge(t-1,r+2) if t>0 else ge(-t-1,3-r)
    m=len(ts)//2; a,b=ts[:m],ts[m:]; z=new()
    for k in range(max(0,r+1-2*len(b)),min(2*len(a),r+1)+1):
        add(-z,le(a,k-1),le(b,r-k))
    for k in range(max(0,r-2*len(b)),min(2*len(a),r)+1):
        add(z,-le(a,k),-le(b,r-k))
    return z
rows=[]; lits=[]
for c in (c for a in G for c in holes([a])):
    for k in range(1,len(c)+1,2):
        for f in it.combinations(c,k):
            ts=tuple(-i-1 if i in f else i+1 for i in c)
            rem=tuple(t for t in ts if abs(t)-1 not in U)
            base=sum((8 if t>0 else 1) if abs(t)-1 in U else (2 if t>0 else 3) for t in ts)
            add(-le(rem,(7-base)//2))
            lits.append([le(rem,(z-base)//2) for z in (9,11,15)])
            rows.append([int(i+1 in ts)-int(-i-1 in ts) for i in range(30)])
R=np.array(rows); neg=(R<0).sum(axis=1); l9,l11,l15=np.array(lits).T
for i in N: add(-ge(i,2),ge(i,3),*l9[R[:,i]!=0])
for i,j in it.combinations(N,2):
    for sg in (-1,1):
        a=abs(R[:,i]+sg*R[:,j])
        add(-ge(i,2),ge(i,3),-ge(j,2),ge(j,3),*l9[a==1],*l11[a==2])
res=new()
for m in range(2048):
    d=np.array([((m>>a)^(m>>b))&1 for a,b in E])
    if not all(d[list(U)]): continue
    h=neg+R@d
    add(-res,*l11[h==3],*l15[h==5])
H=nx.Graph(); H.add_nodes_from(G); H.add_edges_from(E[i] for i in U)
col=nx.bipartite.color(H)
comp={a:min(z) for z in nx.connected_components(H) for a in z}
groups={}; bad=[]
for i in N:
    a,b=E[i]; sig=col[a]^col[b]; c,d=sorted((comp[a],comp[b]))
    if c==d: bad.append(-ge(i,3) if sig else ge(i,2))
    else:
        for j,t in groups.setdefault((c,d),[]):
            for x,y in it.product((1,3),repeat=2):
                if (x!=y)!=(sig!=t):
                    bad.append(conj((ge(i,x),-ge(i,x+1),ge(j,y),-ge(j,y+1))))
        groups[c,d].append((i,sig))
fatal=disj(bad)
words=[x for x in range(128) if x.bit_count()==3]
ALL=(1<<35)-1
dist=[[3-(x&y).bit_count() for y in words] for x in words]
adj=[[sum(1<<j for j in range(35) if p-1<=dist[k][j]<=p)
      for k in range(35)] for p in range(5)]
def coloring(p):
    d=[ALL]*12; a,b=E[U[0]]
    d[a]=1<<words.index(7); d[b]=1<<words.index(56)
    labels=[-1]*12
    def dfs(d):
        sz,i=min((z.bit_count(),i) for i,z in enumerate(d) if z>=0)
        opt=d[i]
        while opt:
            bit=opt&-opt; opt-=bit; c=bit.bit_length()-1
            q=d.copy(); q[i]=-1; labels[i]=c
            for j,e in inc[i]:
                if q[j]>=0:
                    q[j]&=adj[p[e]][c]
                    if not q[j]: break
            else:
                if all(z<0 for z in q) or dfs(q): return True
        return False
    return tuple(labels) if dfs(d) else None

maxinds=list(nx.find_cliques(nx.complement(G)))
scopes=[(tuple(J),tuple(i for i,(a,b) in enumerate(E) if a not in J and b not in J)) for J in maxinds]
allowed=[[conj((ge(i,d),-ge(i,d+2))) for d in range(4)] for i in range(30)]
@lru_cache(120000)
def star(a,signature):
    # A cached star depends only on the tuple of edge predicates for each
    # possible central word, so common permutations of color names vanish.
    return disj(conj(t) for t in signature)
def cover(C):
    fixed=[allowed[i][dist[C[a]][C[b]]] for i,(a,b) in enumerate(E)]
    choose=[]
    for a in range(12):
        ts=set()
        for w in range(35):
            t=tuple(allowed[i][dist[w][C[b]]] for b,i in inc[a])
            if -1 not in t: ts.add(tuple(sorted(x for x in t if x!=1)))
        choose.append(star(a,tuple(sorted(ts))))
    for J,edges in scopes:
        add(*[-fixed[i] for i in edges],*[-choose[a] for a in J])
print("five-unit skeleton",U,"maximal independent terminal sets",Counter(map(len,maxinds)),
      "initial clauses",s.nof_clauses(),flush=True)
rng=np.random.default_rng(535241)
for required,name in [([fatal,res],"all partitions fail, no residual"),
                      ([fatal],"all partitions fail, including cut-reducible"),
                      ([],"all profiles without using the palette or cut-residual theorem")]:
    n=0; why="time limit"; t0=time.monotonic()
    while time.monotonic()-start<246:
        if not s.solve(assumptions=required):
            why="exhausted"; break
        m=set(s.get_model())
        p=np.array([4 if i in U else 1+sum(x in m for x in q[i]) for i in range(30)])
        assert min(2*(R@p)+9*neg)>=9
        C=coloring(p)
        if C is None:
            print("needs unrestricted LP","".join(map(str,p)),flush=True)
            why="unscaled failure"; break
        assert all(p[i]-1<=dist[C[a]][C[b]]<=p[i] for i,(a,b) in enumerate(E))
        cover(C)
        n+=1
        if n%500==0:
            print("progress",name,n,"variables",top,"seconds",round(time.monotonic()-start,1),flush=True)
    print("stage",name,"result",why,"new unrestricted (7:3) covers",n,
          "seconds",round(time.monotonic()-t0,1),flush=True)
    if why!="exhausted": break
```
