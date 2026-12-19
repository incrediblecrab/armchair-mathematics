```python
from pathlib import Path
import sys, json, itertools as it, collections, time, warnings
import networkx as nx
import numpy as np
work=Path("/tmp/threewire_njf3_x4b")
sys.path.insert(0,str(work))
import lib
warnings.filterwarnings("ignore",category=UserWarning,module="networkx")
start=time.monotonic()
cat=lib.catalog()
buckets=collections.defaultdict(list)
def key(g):
    return len(g),nx.weisfeiler_lehman_graph_hash(g,iterations=4)
for i,(_,g) in enumerate(cat):
    buckets[key(g)].append(i)
def add(name,g):
    if not nx.is_connected(g):
        return
    g=nx.convert_node_labels_to_integers(g,ordering="sorted")
    k=key(g)
    if any(nx.is_isomorphic(g,cat[i][1]) for i in buckets[k]):
        return
    buckets[k].append(len(cat));cat.append((name,g))
h=nx.Graph([(0,1)])
for u,v,w in [(0,2,4),(0,3,5),(1,2,6),(1,3,7),(2,3,8)]:
    nx.add_path(h,[u,w,v])
nx.add_cycle(h,range(9,14))
h.add_edges_from((i,i+5) for i in range(4,9))
ts=nx.Graph()
for cyc in [(0,1,2),(5,8,9),(3,6,4,7)]:
    nx.add_cycle(ts,cyc)
ts.add_edges_from([(0,3),(1,4),(2,5),(6,8),(7,9)])
for tag,g in [("H",h),("TS",ts)]:
    for cut in it.combinations(sorted(tuple(sorted(e)) for e in g.edges()),3):
        if len(set(it.chain.from_iterable(cut)))!=6:
            continue
        z=g.copy();z.remove_edges_from(cut);add(f"{tag}-cut:{cut}",z)
print("extended tile counts",len(cat),collections.Counter(len(g) for _,g in cat),flush=True)

helper=r'''
import numpy as np
import itertools as it
P=list(it.permutations(range(4)))
E=list(it.permutations(range(4),2))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],dtype=np.int32)
rev=np.array([E.index((b,a)) for a,b in E],dtype=np.int32)
tri=np.array(list(it.product(range(12),repeat=3)),dtype=np.int32)
weight=np.array([144,12,1],dtype=np.int32)
action=D[:,tri]@weight
rep=np.unique(action.min(axis=0))
orb=np.searchsorted(rep,action.min(axis=0))
toactual=np.argmax(action[:,rep[orb]]==np.arange(1728),axis=0)
wire=list(it.permutations(range(3)))
W=np.array([tri[:,p]@weight for p in wire],dtype=np.int32)
flip=rev[tri]@weight
assert len(rep)==74 and np.array_equal(action[toactual,rep[orb]],np.arange(1728))
def expand(t,norm):
    base=t.reshape((12,)*5)
    z=np.empty((12,)*6,dtype=bool)
    for i,p in enumerate(norm):
        z[i]=base[np.ix_(p,p,p,p,p)]
    return z
'''
(work/"seam.py").write_text(helper)
import seam
old=np.load(work/"four.npz")
bases=[];tiles=[];mats=[];sizes=[]
for i,(name,g) in enumerate(cat):
    if str(i) in old:
        tab=np.unpackbits(old[str(i)],bitorder="little")[:12**5].view(np.bool_)
    else:
        tab,_=lib.four(g)
    z=seam.expand(tab,lib.norm)
    ports=sorted(v for v,d in g.degree() if d==2)
    autos=[tuple(ports.index(a[v]) for v in ports)
           for a in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    tiles.append(dict(name=name,n=len(g),edges=sorted(tuple(sorted(e)) for e in g.edges()),
                      ports=ports,four=int(z.sum())))
    for l in it.combinations(range(6),3):
        if min(tuple(sorted(a[x] for x in l)) for a in autos)!=l:
            continue
        r=tuple(x for x in range(6) if x not in l)
        A=z.transpose(l+r).reshape(1728,1728)[seam.flip[seam.rep]]
        M=np.packbits(A,axis=1,bitorder="little")
        assert int(A.sum(axis=1)@np.bincount(seam.orb))==int(z.sum())
        mats.append(M);bases.append((i,l,r))
        sizes.append((int(A.any(axis=1).sum()),int(np.unique(seam.orb[np.flatnonzero(A.any(axis=0))]).size)))
    if i%50==49:
        print("indexed",i+1,"tiles",len(bases),"base splits",round(time.monotonic()-start,1),flush=True)
(work/"tiles.json").write_text(json.dumps(tiles))
(work/"bases.json").write_text(json.dumps(bases))
np.save(work/"base.npy",np.array(mats))
print("canonical unordered-wire splits",len(bases),
      "four input/output orbit support ranges",np.min(sizes,axis=0),np.max(sizes,axis=0),
      "matrix shape",mats[0].shape)
print("smallest support products (base, tile, L, R, orbit supports)")
for j in sorted(range(len(bases)),key=lambda j:sizes[j][0]*sizes[j][1])[:12]:
    print(j,*bases[j],sizes[j])
print("seconds",round(time.monotonic()-start,2))
```
