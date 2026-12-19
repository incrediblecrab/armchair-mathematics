```python
import itertools as I, time
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

t0=time.monotonic()
P=list(I.permutations(range(3))); Q=list(I.permutations(range(4)))
def raw():
    H=nx.Graph([(0,1)])
    for k,(a,b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4):
        H.add_edges_from([(a,k),(k,b),(k,k+5)])
    nx.add_cycle(H,range(9,14))
    M=nx.Graph()
    def site(o,cs,ps):
        for c in cs: nx.add_cycle(M,[o+x for x in c])
        for p in ps: nx.add_path(M,[o+x for x in p])
    site(0,[(0,1,8),(3,9,5,10),(6,7,11)],[(0,6),(1,2,3),(2,4,5),(4,7)])
    site(12,[(0,1,6),(0,1,8,2,9,4),(3,5,7,10)],[(2,3),(4,11,5),(6,7)])
    for o in (24,34,44): site(o,[(0,6,1,7),(3,8,5,9)],[(0,4,2,1),(2,3),(4,5)])
    ports=[(11,8,10,9),(22,20,21,23)]+[tuple(o+x for x in (9,8,7,6)) for o in (24,34,44)]
    for i,j in I.combinations(range(5),2): M.add_edge(ports[i][j-1],ports[j][i])
    for keep in I.combinations(range(5),2):
        cut=[i for i in range(5) if i not in keep]
        L=[4+i for i in cut]; R=[9+i for i in cut]
        g=H.copy(); g.remove_edges_from(zip(L,R))
        for d in range(3):
            for seq in I.product(tuple(I.product(range(3),repeat=2)),repeat=d):
                h=g.copy(); l=L.copy(); r=R.copy()
                for s,(i,j) in enumerate(seq):
                    a=14+2*s; b=a+1
                    h.add_edges_from([(l[i],a),(a,b),(b,r[j])]); l[i]=a; r[j]=b
                yield ('S'+str(d),keep,seq),h,tuple(l),tuple(r)
    for name,g in [('H',H),('M',M)]:
        for u,v in I.combinations(sorted(g),2):
            if nx.shortest_path_length(g,u,v)<3: continue
            h=g.copy(); h.remove_nodes_from((u,v))
            if nx.is_connected(h): yield (name,u,v),h,tuple(sorted(g[u])),tuple(sorted(g[v]))
def tiles():
    ts=[]; groups=defaultdict(list)
    match=nx.algorithms.isomorphism.categorical_node_match('side',0)
    for t in raw():
        key,g,l,r=t
        for v in g: g.nodes[v]['side']=1 if v in l else 2 if v in r else 0
        sig=(key[0],nx.weisfeiler_lehman_graph_hash(g,node_attr='side',iterations=6))
        if not any(nx.is_isomorphic(ts[i][1],g,node_match=match) for i in groups[sig]):
            groups[sig].append(len(ts)); ts.append(t)
    return ts
def solver(t):
    _,g,l,r=t
    vs=sorted(g); n=len(vs); ix={v:i for i,v in enumerate(vs)}
    nb=[[ix[w] for w in g[v]] for v in vs]+[[] for j in range(6)]
    ends=tuple(z for j,v in enumerate(l) for z in (n+j,ix[v]))+tuple(
        z for j,v in enumerate(r) for z in (ix[v],n+3+j))
    for j,v in enumerate(l+r): nb[ix[v]].append(n+j); nb[n+j].append(ix[v])
    x=lambda v,c:4*v+c+1
    cnf=[]
    for v,adj in enumerate(nb):
        row=[x(v,c) for c in range(4)]
        cnf.append(row); cnf.extend([[-a,-b] for a,b in I.combinations(row,2)])
        for w in adj:
            if v<w: cnf.extend([[-x(v,c),-x(w,c)] for c in range(4)])
        if v<n:
            a,b,d=adj
            for c in range(4): cnf.append([-x(a,c),-x(b,c),-x(d,c)])
            for i,j,k in I.permutations(range(4),3): cnf.append([-x(a,i),-x(b,j),-x(d,k)])
    return Solver(name='g4',bootstrap_with=cnf),ends

def canon(a):
    d={}; return tuple(d.setdefault(x,len(d)) for x in a)
def perm(a,p): return tuple(a[2*i+j] for i in p for j in (0,1))
def sw(a): return tuple(a[i^1] for i in range(6))
def shape(a): return min(canon(perm(a,p)) for p in P)
shapes=sorted({shape(sum(w,())) for w in I.product(I.permutations(range(4),2),repeat=3)})
idx={}; blocks=[]
for s in shapes:
    blocks.append([idx.setdefault(canon(perm(s,p)+tuple(g[x] for x in perm(s,q))),len(idx))
                   for p,q,g in I.product(P,P,Q)])
rev=[shapes.index(shape(sw(s))) for s in shapes]
blocks=np.array(blocks,np.int32).reshape(len(shapes),36,24)
patterns=np.array(list(idx),np.int32)
ts=tiles()
print('tiles, shapes, joint SAT cases per tile:',len(ts),len(shapes),len(idx),flush=True)

# A signature needs only be a LOWER bound. Where the density statistics
# already dominate a fixed prior signature (coordinatewise), use that
# prior bound. Otherwise compute this tile's exact statistics. Here use
# exact statistics throughout and remove dominated signatures afterwards.
stats=[]; N=len(ts)
for ti,t in enumerate(ts):
    sl,ends=solver(t)
    ass=(patterns+(np.array(ends,dtype=np.int32)*4+1)).tolist()
    z=np.fromiter((sl.solve(assumptions=q) for q in ass),np.uint8,count=len(ass))
    sl.delete()
    m=z[blocks].sum(axis=2,dtype=np.int32)
    # entries per shape: total/864, worst conditional relative-permutation
    # count /24, number of strictly-majority wire orderings /36,
    # nonempty wire orderings /36, and full wire orderings /36.
    v=np.stack([m.sum(1),m.min(1),(m>12).sum(1),(m>0).sum(1),(m==24).sum(1)],axis=1)
    stats.extend([v,v[rev]])
    if (ti+1)%200==0: print('processed',ti+1,round(time.monotonic()-t0,1),flush=True)
stats=np.array(stats,np.int32)
uniq,ids,cts=np.unique(stats.reshape(len(stats),-1),axis=0,return_inverse=True,return_counts=True)
print('distinct oriented density signatures:',len(uniq),flush=True)
# Pick an inclusion-minimum below each signature; enumerate classes of
# this assignment, not 2294**3 identical-or-dominated products.
order=np.argsort(uniq.sum(1),kind='stable')
mins=[]; cat=np.zeros(len(uniq),np.int32)
for k in order:
    candidates=np.flatnonzero(np.all(uniq[mins]<=uniq[k],axis=1)) if mins else []
    if len(candidates): cat[k]=candidates[0]
    else: cat[k]=len(mins); mins.append(k)
mi=uniq[mins].reshape(len(mins),len(shapes),5)
weights=np.bincount(cat[ids],minlength=len(mins))
print('minima',len(mins),'class sizes',sorted(weights.tolist(),reverse=True)[:20],flush=True)

# With independent, uniform wire orders and global palette permutations
# on the seams, the mean number of failing tiles proves closure if <1.
# Alternatively sample only wire orders first. The palette-permutation
# product closes if two factors contain >12 elements and the third is
# nonempty, or one is full and the others nonempty.
def pairtest(a,b):
    return np.any((a[...,0]+b[...,0]>864) |
                  (a[...,1]+b[...,1]>24) |
                  (a[...,2]+b[...,2]>36) |
                  (a[...,4]+b[...,3]>36) | (a[...,3]+b[...,4]>36),axis=-1)
def triptest(a,b,c):
    return np.any((a[...,0]+b[...,0]+c[...,0]>1728) |
        ((a[...,1]+b[...,1]>24)&(c[...,1]>0)) |
        ((b[...,1]+c[...,1]>24)&(a[...,1]>0)) |
        ((c[...,1]+a[...,1]>24)&(b[...,1]>0)) |
        (a[...,2]+b[...,2]+c[...,3]>72) | (b[...,2]+c[...,2]+a[...,3]>72) |
        (c[...,2]+a[...,2]+b[...,3]>72) |
        (a[...,4]+b[...,3]+c[...,3]>72) | (b[...,4]+c[...,3]+a[...,3]>72) |
        (c[...,4]+a[...,3]+b[...,3]>72),axis=-1)
bp=sum(int(weights[i])*int(weights[~pairtest(a,mi)].sum()) for i,a in enumerate(mi))
print('unresolved ordered tile directions for pairs (out of %d):'%(2*N)**2,bp,flush=True)
if len(mi)<340:
    bt=0; ex=[]
    for i,a in enumerate(mi):
        for j in range(i+1):
            fail=~triptest(a,mi[j],mi)
            bt+=int(weights[i])*int(weights[j])*(1+(i!=j))*int(weights[fail].sum())
            if fail.any() and len(ex)<5:
                ex.append(tuple((ts[h//2][0],h%2) for k in (i,j,np.flatnonzero(fail)[0])
                                for h in [int(np.flatnonzero(ids==mins[k])[0])]))
    print('unresolved ordered tile directions for triples (out of %d):'%(2*N)**3,bt,'examples',ex,flush=True)
# Also report counts using exact, undominated signatures for pairs.
u=uniq.reshape(len(uniq),len(shapes),5)
bp=sum(int(cts[i])*int(cts[~pairtest(a,u)].sum()) for i,a in enumerate(u))
print('unresolved exact-signature ordered pairs:',bp,flush=True)
for nm in ['S0','S1','S2','H','M']:
    sel=[2*i+d for i,t in enumerate(ts) if t[0][0]==nm for d in range(2)]
    best=stats[sel,:,0].max(axis=1)
    print(nm,'best same-shape density numerator over 864: min,median,max',
          int(best.min()),float(np.median(best)),int(best.max()),flush=True)
print('seconds',round(time.monotonic()-t0,1))
```
