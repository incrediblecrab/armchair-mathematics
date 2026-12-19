```python
from pathlib import Path
import sys, os, time
sys.path.insert(0, os.getcwd())
from q41_replace_lib import *
import numpy as np
from collections import Counter
import hashlib

extra = r'''
from q41_replace_lib import *
def instance(g,p,k=4):
    check(g,p)
    n=len(g); L=lambda v,a:k*v+a+1
    nbr=[list(g[v]) for v in range(n)]
    for i,v in enumerate(p): nbr[v].append(n+i)
    f=[]
    for v in range(n+len(p)):
        row=[L(v,a) for a in range(k)]
        f.append(row); f.extend([-a,-b] for a,b in combinations(row,2))
    bad=list(permutations(range(k),3))+[(a,)*3 for a in range(k)]
    for v,(x,y,z) in enumerate(nbr):
        for u in (x,y,z):
            if v<u: f.extend([-L(v,a),-L(u,a)] for a in range(k))
        f.extend([-L(x,a),-L(y,b),-L(z,c)] for a,b,c in bad)
    return f,L,nbr
def orbitkey(w):
    pairs=tuple(zip(w[::2],w[1::2]))
    return min(tuple(sorted(4*z[a]+z[b] for a,b in pairs)) for z in permutations(range(4)))
def opened():
    bridges=set(map(frozenset,nx.bridges(A)))
    for e in sorted(tuple(sorted(e)) for e in A.edges if not set(e)&set(ap) and frozenset(e) not in bridges):
        g=A.copy(); g.remove_edge(*e)
        yield e,g,ap+e
'''
Path("q41_replace_more.py").write_text(extra)
from q41_replace_more import *
r,rp=residual()
f,L,nbr=instance(r,rp)
wit=bytearray()
with Solver(name='g4',bootstrap_with=f) as s:
    for w in words(4):
        order=[v for i,x in enumerate(rp) for v in (len(r)+i,x)]
        assert s.solve(assumptions=[L(v,a) for v,a in zip(order,w)])
        m=set(s.get_model())
        c=[next(a for a in range(4) if L(v,a) in m) for v in range(len(r)+4)]
        assert tuple(c[v] for v in order)==w
        assert all(all(c[v]!=c[u] for u in ns) and len({c[u] for u in ns})==2 for v,ns in enumerate(nbr))
        wit.extend(c)
print("independently checked residual witnesses",len(wit)//46,hashlib.sha256(wit).hexdigest(),flush=True)
kt=np.load('q41_replace_K.npy'); kw=[w for w,b in zip(words(5),kt) if b]
for tri in combinations(range(5),3):
    realized={canon(w[2*i+b] for i in tri for b in (1,0)) for w in kw}
    missing=set(words(3))-realized
    print('K reversed triple',tri,len(realized),'/',len(words(3)),'missing',sorted(''.join(map(str,w)) for w in missing)[:18])
print(flush=True)
# Index the S4 x S6 orbits cheaply: enumerate multisets before applying colour permutations.
from itertools import combinations_with_replacement
tokens=[4*a+b for a in range(4) for b in range(4) if a!=b]
keyof={}; keys=[]
for t in combinations_with_replacement(tokens,6):
    if t in keyof: continue
    idx=len(keys); keys.append(t)
    for z in permutations(range(4)):
        tt=tuple(sorted(4*z[a//4]+z[a%4] for a in t))
        keyof[tt]=idx
W=words(6)
ids=np.fromiter((keyof[tuple(sorted(4*a+b for a,b in zip(w[::2],w[1::2])))] for w in W),dtype=np.int32,count=len(W))
core=np.ones(len(keys),dtype=bool)
seeds=[]
for e,g,p in opened():
    start=time.monotonic()
    t=np.array(table(g,p),dtype=bool); seeds.append(t)
    core[np.unique(ids[~t])]=False
    print('open',e,'accept',int(t.sum()),'of',len(t),'remaining full orbits',int(core.sum()),'sec',round(time.monotonic()-start,1),flush=True)
np.save('q41_replace_seeds.npy',np.array(seeds))
np.save('q41_replace_core.npy',np.array(keys,dtype=np.uint8)[core])
print('all-order all-cut common core',int(core.sum()),'of',len(keys),'orbits;',int(core[ids].sum()),'ordered colour orbits; examples',np.array(keys)[core][:12].tolist())
```
