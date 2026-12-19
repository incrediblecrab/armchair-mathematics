```python
import itertools as it
import json
import tempfile
from pathlib import Path
from collections import Counter
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import floyd_warshall

work = Path(tempfile.mkdtemp(prefix="ico24_", dir="."))
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
idx = {e:i for i,e in enumerate(E)}
F = [t for t in it.combinations(range(12),3) if all(e in idx for e in it.combinations(t,2))]
D = nx.Graph()
D.add_nodes_from(range(len(F)))
for i,j in it.combinations(range(len(F)),2):
    common = tuple(sorted(set(F[i]) & set(F[j])))
    if len(common)==2:
        D.add_edge(i,j,cross=idx[common])
slits = []
for i in D:
    dist = nx.single_source_shortest_path_length(D,i)
    opp, = [j for j in D if dist[j]==max(dist.values())]
    if i<opp:
        slits.extend(sorted(nx.all_shortest_paths(D,i,opp)))
perms = sorted(tuple(a[v] for v in range(12))
               for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
A = np.array(list(map(int,"332111344344331323434123411142")),dtype=np.int8)
B = np.array(list(map(int,"432434111134112233132212414344")),dtype=np.int8)
Bs = [B[[idx[tuple(sorted((s[u],s[v])))] for u,v in E]] for s in perms]
assert len(perms)==120 and len(E)==30 and len(F)==20

def parity_girth(u,v,p,g):
    # Explicit sparse entries preserve zero-length even paths after reduction.
    i = np.concatenate((u,u+24,u,u+24))
    j = np.concatenate((v,v+24,v+24,v))
    w = np.concatenate((2*p,2*p,g-2*p,g-2*p))
    mat = csr_matrix((w,(i,j)),shape=(48,48))
    d = floyd_warshall(mat,directed=False)
    return int(np.diag(d[:24,24:]).min())  # all finite distances are small exact integers

def reducing_cut(u,v,p,T):
    adj = [[] for _ in range(24)]
    for x,y in zip(u[p==4],v[p==4]):
        adj[x].append(y)
        adj[y].append(x)
    comp = [-1]*24
    bit = np.zeros(24,dtype=np.uint8)
    nc=0
    for root in range(24):
        if comp[root]>=0:
            continue
        comp[root]=nc
        stack=[root]
        while stack:
            x=stack.pop()
            for y in adj[x]:
                if comp[y]<0:
                    comp[y]=nc
                    bit[y]=1-bit[x]
                    stack.append(y)
                elif bit[x]==bit[y]:
                    return None
        nc+=1
    # Fix component zero's flip to zero, exhausting cuts up to complement.
    flip=np.arange(1<<(nc-1),dtype=np.uint32)[:,None]*2
    z=((flip>>np.array(comp,dtype=np.uint32))&1).astype(np.int8)^bit.astype(np.int8)
    q=p-(z[:,u]^z[:,v])
    a,b,c=(q[:,col] for col in T.T)
    ok=((a<=b+c)&(b<=a+c)&(c<=a+b)&(a+b+c<=7)).all(axis=1)
    for h in np.flatnonzero(ok):
        if parity_girth(u,v,q[h],7)>=7:
            return sum(int(x)<<i for i,x in enumerate(z[h]))
    return None

stats=Counter()
survivors=[]
cut_examples=[]
cores=[]
for si,slit in enumerate(slits):
    crossed={D[a][b]["cross"] for a,b in zip(slit,slit[1:])}
    edges=[(u+12*s,v+12*(s^(j in crossed))) for s in (0,1)
           for j,(u,v) in enumerate(E)]
    H=nx.Graph(edges)
    assert len(H)==24 and H.number_of_edges()==60 and nx.is_connected(H) and nx.check_planarity(H)[0]
    lookup={tuple(sorted(e)):i for i,e in enumerate(edges)}
    T=np.array([[lookup[e] for e in it.combinations(t,2)]
                for t in it.combinations(range(24),3)
                if all(e in lookup for e in it.combinations(t,2))])
    u,v=np.array(edges).T
    cores.append(edges)
    for pi,b in enumerate(Bs):
        if max(abs(A-b))<2:
            stats["pullback-not-excluded"]+=1
            continue
        p=np.concatenate((A,b))
        g=parity_girth(u,v,p,9)
        stats[f"odd-girth-{g}"]+=1
        if g<9:
            continue
        cut=reducing_cut(u,v,p,T)
        if cut is not None:
            stats["cut-reducible"]+=1
            if len(cut_examples)<4:
                cut_examples.append((si,pi,cut))
        else:
            stats["survivor"]+=1
            survivors.append((si,pi))

data=dict(E=E,F=F,slits=slits,perms=perms,A=A.tolist(),Bs=[b.tolist() for b in Bs],
          cores=cores,survivors=survivors)
(work/"screen.json").write_text(json.dumps(data))
print("work", str(work), "slits",len(slits),"relative symmetries",len(perms),
      "distinct second profiles",len(set(tuple(b) for b in Bs)))
print("counts",dict(stats),"example reducing cuts",cut_examples)
by=Counter(s for s,_ in survivors)
print("survivors per slit",[by[i] for i in range(len(slits))])
if survivors:
    s,i=survivors[0]
    print("first survivor",s,i,"slit faces",[F[j] for j in slits[s]],
          "permutation",perms[i],"sheet 1","".join(map(str,Bs[i])))
```
