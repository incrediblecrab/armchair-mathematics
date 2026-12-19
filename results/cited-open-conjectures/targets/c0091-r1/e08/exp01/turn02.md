```python
from pathlib import Path
import sys, os, shutil, hashlib
sys.path.insert(0, os.getcwd())
f = Path("q41_replace_lib.py")
if not f.is_file():
    f.write_text(r'''
from itertools import combinations, permutations, product
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver
def graph(cycles,paths):
    g=nx.Graph()
    for c in cycles: nx.add_cycle(g,c)
    for p in paths: nx.add_path(g,p)
    return g
A=graph([(0,1,8),(3,9,5,10),(6,7,11)],[(0,6),(1,2,3),(2,4,5),(4,7)])
B=graph([(0,1,6),(0,1,8,2,9,4),(3,5,7,10)],[(2,3),(4,11,5),(6,7)])
C=graph([(0,6,1,7),(3,8,5,9)],[(0,4,2,1),(2,3),(4,5)])
ap,bp,cp=(11,8,10,9),(10,8,9,11),(9,8,7,6)
K=nx.Graph([(0,1)])
for t,(a,b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4): nx.add_path(K,[a,t,b])
kp=(4,5,6,7,8)
def check(g,p):
    assert set(g)==set(range(len(g))) and nx.is_connected(g)
    assert not nx.number_of_selfloops(g) and len(set(p))==len(p)
    assert all(g.degree(v)==3-(v in p) for v in g)
def residual():
    g=nx.Graph(); ports={}
    for i,(h,p) in enumerate([(B,bp),(C,cp),(C,cp),(C,cp)],1):
        off=len(g); g.update(nx.relabel_nodes(h,lambda x:x+off))
        ports[i]=dict(zip([j for j in range(5) if j!=i],[off+x for x in p]))
    for i,j in combinations(range(1,5),2): g.add_edge(ports[i][j],ports[j][i])
    return g,tuple(ports[i][0] for i in range(1,5))
@lru_cache(None)
def words(n,k=4):
    def gen(w,m):
        if len(w)==2*n: yield w; return
        for a in range(min(m+1,k-1)+1):
            if len(w)%2 and a==w[-1]: continue
            yield from gen(w+(a,),max(a,m))
    return list(gen((),-1))
def canon(w):
    d={}; return tuple(d.setdefault(x,len(d)) for x in w)
def table(g,p,k=4,reverse=False):
    check(g,p); n=len(g); L=lambda v,a:k*v+a+1
    clauses=[]; nbr=[list(g[v]) for v in range(n)]
    for i,v in enumerate(p): nbr[v].append(n+i)
    for v in range(n+len(p)):
        row=[L(v,a) for a in range(k)]
        clauses.append(row); clauses.extend([-a,-b] for a,b in combinations(row,2))
    bad=list(permutations(range(k),3))+[(a,)*3 for a in range(k)]
    for v in g:
        x,y,z=nbr[v]
        for u in nbr[v]:
            if v<u: clauses.extend([-L(v,a),-L(u,a)] for a in range(k))
        for a,b,c in bad: clauses.append([-L(x,a),-L(y,b),-L(z,c)])
    order=[v for i,x in enumerate(p) for v in ((n+i,x) if reverse else (x,n+i))]
    with Solver(name='g4',bootstrap_with=clauses) as s:
        return [s.solve(assumptions=[L(v,a) for v,a in zip(order,w)]) for w in words(len(p),k)]
''')
from q41_replace_lib import *
import numpy as np
from collections import Counter
r,rp=residual()
for name,g,p,rev in [('res',r,rp,True),('A',A,ap,False),('K',K,kp,False)]:
    t=np.array(table(g,p,reverse=rev),dtype=bool)
    np.save('q41_replace_'+name+'.npy',t)
    print(name,len(g),int(t.sum()),'of',len(t),
          hashlib.sha256(np.packbits(t,bitorder='little').tobytes()).hexdigest(),flush=True)
    if name=='res':
        w=words(4)
        print('accepted by (#replacement-end colours,#exterior colours):',
              sorted(Counter((len(set(x[::2])),len(set(x[1::2]))) for x,b in zip(w,t) if b).items()),flush=True)
R=np.load('q41_replace_res.npy')
T=np.load('q41_replace_A.npy')
W=words(4); idx={x:i for i,x in enumerate(W)}
sizes=[]
for perm in permutations(range(4)):
    sizes.append(sum(bool(T[i] and R[idx[canon(w[2*j+b] for j in perm for b in (0,1))]]) for i,w in enumerate(W)))
print('A overlap identity/min/max, histogram',sizes[0],min(sizes),max(sizes),sorted(Counter(sizes).items()))
print('tools',{x:shutil.which(x) for x in ['geng','nauty-geng','genreg','dreadnaut','g++','clang++']})
print('eligible A edges',sorted(tuple(sorted(e)) for e in A.edges if not set(e)&set(ap) and frozenset(e) not in set(map(frozenset,nx.bridges(A)))))
```
