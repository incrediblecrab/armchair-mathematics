```python
import itertools as I, time
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start=time.monotonic()
def parents():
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
    p=[(11,8,10,9),(22,20,21,23)]+[tuple(o+x for x in (9,8,7,6)) for o in (24,34,44)]
    for i,j in I.combinations(range(5),2): M.add_edge(p[i][j-1],p[j][i])
    return H,M
def raw():
    H,M=parents()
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
    groups=defaultdict(list); ts=[]
    match=nx.algorithms.isomorphism.categorical_node_match('side',0)
    for key,h,l,r in raw():
        for v in h: h.nodes[v]['side']=1 if v in l else 2 if v in r else 0
        sig=(key[0],nx.weisfeiler_lehman_graph_hash(h,node_attr='side',iterations=6))
        if not any(nx.is_isomorphic(ts[i][1],h,node_match=match) for i in groups[sig]):
            groups[sig].append(len(ts)); ts.append((key,h,l,r))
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

# Put distinguished wires at one fixed position on each seam. The other
# two wires have common endpoint pair A; distinguished wire has pair B.
# A ranges over the directed edges of a perfect matching of the palette.
# States on different seams may choose DIFFERENT A and B on the SAME palette.
E=list(I.permutations(range(4),2))
S=[(a,b) for a in ((0,1),(1,0),(2,3),(3,2)) for b in E]
n=len(S)
def word(s,i): return sum((s[k==i] for k in range(3)),())
def canon(s):
    m={};return tuple(m.setdefault(c,len(m)) for c in s)
keys={}; indices=[]
for i,j in I.product(range(3),repeat=2):
    ix=[]
    for a,b in I.product(S,repeat=2):
        k=canon(word(a,i)+word(b,j))
        ix.append(keys.setdefault(k,len(keys)))
    indices.append(ix)
indices=np.array(indices).reshape(9,n,n)
flip=[S.index((a[::-1],b[::-1])) for a,b in S]
def bits(a): return int.from_bytes(np.packbits(a.ravel(),bitorder='little').tobytes(),'little')
def mat(a):
    return np.unpackbits(np.frombuffer(a.to_bytes((n*n+7)//8,'little'),np.uint8),bitorder='little')[:n*n].reshape(n,n)
def minima(xs):
    out=[]
    for x in sorted(set(xs),key=lambda a:(a.bit_count(),a)):
        if not any((y&x)==y for y in out): out.append(x)
    return out
ts=tiles()
print('states, joint orbits across slot choices, tiles:',n,len(keys),len(ts),flush=True)
U=defaultdict(set); kernels=defaultdict(set); empty=Counter()
patterns=np.array(list(keys),dtype=np.int32)
for tnum,t in enumerate(ts,1):
    sl,ends=solver(t)
    ass=(patterns+(np.array(ends)*4+1)).tolist()
    tab=np.fromiter((sl.solve(assumptions=q) for q in ass),np.uint8,count=len(ass))
    sl.delete()
    A=tab[indices]
    B=A.transpose(0,2,1)[:,flip,:][:,:,flip]
    name=t[0][0]
    for mats in (A,B):
        ms=[bits(m) for m in mats]
        U[name].update(ms)
        kernels[name].add(bits(np.bitwise_and.reduce(mats)))
        empty[name]+=ms.count(0)
    if tnum%250==0: print('tables',tnum,'seconds',round(time.monotonic()-start,1),flush=True)

for k in U:
    print(k,'distinct',len(U[k]),'empty oriented slots',empty[k],'empty common kernel',0 in kernels[k],flush=True)

def evaluate(fams,lab,allow3=True):
    union=set.union(*fams)
    ms=minima(union-{0})
    trs=[bits(mat(m).T) for m in ms]
    bad=sum(not(a&b) for a in ms for b in trs)
    print(lab,'empty?',0 in union,'positive minima',len(ms),'nonclosing minimal pairs',bad,'/',len(ms)**2,flush=True)
    if allow3 and len(ms)<=220 and time.monotonic()-start<225:
        mats=[mat(m) for m in ms]
        prods=Counter(bits((a@b)!=0) for a,b in I.product(mats,repeat=2))
        bad3=sum(v*sum(not(p&q) for q in trs) for p,v in prods.items())
        print(lab,'pair products',len(prods),'nonclosing minimal triples',bad3,'/',len(ms)**3,flush=True)
evaluate(list(kernels.values()),'kernels')
evaluate([U[k] for k in ['S2','H','M']],'two rungs + deletions')
evaluate(list(U.values()),'all slots')
print('elapsed',round(time.monotonic()-start,1))
```
