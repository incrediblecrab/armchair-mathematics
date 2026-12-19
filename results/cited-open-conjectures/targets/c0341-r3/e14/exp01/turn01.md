```python
import os, tempfile, sys
from pathlib import Path
work = Path(tempfile.mkdtemp(prefix="ico_strength_"))
print("work =", work, flush=True)
src = r'''
import itertools as it
from collections import Counter
import numpy as np
import networkx as nx

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
idx = {e:i for i,e in enumerate(E)}
U = (1<<30)-1
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def edges(s):
    return [E[i] for i in bits(s)]
def automaps():
    for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        yield [1<<idx[tuple(sorted((a[u],a[v])))] for u,v in E]
AUT=list(automaps())
def images(s):
    ii=list(bits(s))
    return {sum(row[i] for i in ii) for row in AUT}
def reps():
    level=[0]
    for d in range(1,7):
        seen=set(); new=[]
        for s in level:
            for i in bits(U^s):
                t=s|1<<i
                if t in seen: continue
                H=nx.Graph(edges(t))
                if max(dict(H.degree()).values())>2 or not nx.is_bipartite(H):
                    seen.add(t)
                    continue
                orb=images(t)
                seen.update(orb); new.append(min(orb))
        level=sorted(new)
        if d>=5:
            yield d,[s for s in level if not nx.is_connected(nx.Graph(edges(s)))]
def masks(s):
    x=np.arange(4096)
    for u,v in edges(s):
        x=x[((x>>u)&(x>>v)&1)==0]
    return x
def og(p):
    # An odd closed walk lifts to a path between opposite sheets.
    D=np.full((24,24),100,dtype=np.int16); np.fill_diagonal(D,0)
    for (u,v),a in zip(E,p):
        for j in (0,1):
            for k,w in ((j,2*a),(1-j,9-2*a)):
                x,y=2*u+j,2*v+k
                D[x,y]=D[y,x]=w
    for i in range(24):
        D=np.minimum(D,D[:,i,None]+D[None,i,:])
    return int(min(D[2*i,2*i+1] for i in range(12)))
def no3(s):
    # Every chord of a two-unit path must have label 1.
    # Set all other nonunits to 2, then explicitly verify this choice.
    N=[set() for _ in range(12)]
    for u,v in edges(s): N[u].add(v); N[v].add(u)
    return tuple(4 if s>>i&1 else 1 if N[u]&N[v] else 2 for i,(u,v) in enumerate(E))
'''
(work/"ico.py").write_text(src)
sys.path.insert(0,str(work))
from ico import *
assert len(AUT)==120 and nx.check_planarity(G)[0]
from collections import defaultdict
for d,L in reps():
    (work/f"reps{d}").write_text("\n".join(map(str,L)))
    tally=Counter(); bymask=defaultdict(Counter); example={}
    for s in L:
        h=og(no3(s))
        tally[h]+=1
        bymask[len(masks(s))][h]+=1
        if h==9 and h not in example: example[h]=(s,''.join(map(str,no3(s))))
    print(d,"disconnected bipartite nonbranching orbits",len(L),
          "canonical no-3 odd girths",sorted(tally.items()),"example",example,flush=True)
    print("independent-mask count : (all, no-3 eligible)",
          {n:(sum(c.values()),c[9]) for n,c in sorted(bymask.items())},flush=True)
```
