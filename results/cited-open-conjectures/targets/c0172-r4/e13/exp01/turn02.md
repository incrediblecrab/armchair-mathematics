```python
import sys, pathlib
work=pathlib.Path("/tmp/four_edge_seam_ancstm1n")
sys.path.insert(0,str(work))
from seam import *
extra=r'''
from seam import *
import random
from collections import Counter
ROOT=Path(__file__).parent
def encode(G):
    return nx.to_graph6_bytes(nx.convert_node_labels_to_integers(G,ordering="sorted"),header=False).strip()
def contraction_children(code):
    g=nx.from_graph6_bytes(code)
    out=[]
    for a,b in sorted(g.edges()):
        c=nx.contracted_nodes(g,a,b,self_loops=False)
        if c.number_of_edges()!=3*len(c)-6 or min(dict(c.degree()).values())<4: continue
        if nx.node_connectivity(c)<4: continue
        if not any(nx.is_isomorphic(c,old) for old in out): out.append(c)
    return [encode(c) for c in out]
def doublewheel(n):
    k=n-2
    g=nx.cycle_graph(k)
    g.add_edges_from((i,j) for i in range(k) for j in (k,k+1))
    return encode(g)
def ancestor_score(code):
    g=nx.from_graph6_bytes(code)
    return max((sum(g.degree(w)==4 for w in g[v]),g.degree(v)) for v in g if g.degree(v)>=6)
def first_pool():
    pool=[L,H]
    for root in (L,H):
        c=sorted(contraction_children(root),key=lambda x:(ancestor_score(x),x),reverse=True)
        for k in sorted({0,len(c)//2}):
            if not c: break
            pool.append(c[k])
            t=sorted(contraction_children(c[k]),key=lambda x:(ancestor_score(x),x),reverse=True)
            if t: pool.append(t[0])
    pool.extend(doublewheel(n) for n in (16,17,18))
    return list(dict.fromkeys(pool))
def blank():
    return dict(freq=Counter(),rep={},done={},calls=0)
def load():
    p=ROOT/"db.pkl"
    return pickle.loads(p.read_bytes()) if p.exists() else blank()
def save(db):
    p=ROOT/"db.pkl"
    q=p.with_suffix(".tmp")
    q.write_bytes(pickle.dumps(db))
    q.replace(p)
def add_disk(db,g,h):
    if (g,h) in db['done']: return
    d=Disk(g,h)
    local=Counter()
    calls=0
    for i in range(len(d.rim)):
        ms,ncalls=d.path_masks(i)
        calls+=ncalls
        freq=Counter(ms)
        first=dict(zip(reversed(ms),reversed(d.U)))
        for m,num in freq.items():
            for val,sign in ((m,1),(reverse_mask(m),-1)):
                local[val]+=num
                db['rep'].setdefault(val,(g,h,i,sign,first[m]))
    db['calls']+=calls
    db['done'][g,h]=(len(d.rim),d.n,sum(local.values()),min(map(int.bit_count,local)))
    db['freq'].update(local)
def inspect(db):
    freq=db['freq']
    small=[]
    for m in sorted(freq,key=lambda x:(x.bit_count(),x)):
        if not any((s&m)==s for s in small): small.append(m)
    common=(1<<51)-1
    for m in small: common &= m
    best=min(((a&b).bit_count(),a,b) for i,a in enumerate(small) for b in small[i:])
    pats=lambda m:["".join(map(str,p)) for i,p in enumerate(patterns) if m>>i&1]
    print("parents per order",Counter(c[0]-63 for c in {g for g,h in db['done']}),
          "deletions",len(db['done']),"oriented maximal-marking cases",sum(freq.values()),
          "SAT decisions",db['calls'])
    print("unique/minimal masks",len(freq),len(small),"mask size range",min(map(int.bit_count,freq)),max(map(int.bit_count,freq)),
          "globally common",pats(common),"minimum pair intersection",best[0],pats(best[1]&best[2]))
    print("extremizers",[(db['rep'][m],hex(m)) for m in best[1:]],flush=True)
    return small
'''
(work/"extra.py").write_text(extra)
from extra import *
pool=first_pool()
(work/"pool.pkl").write_bytes(pickle.dumps(pool))
# Start with L and H, then include long, thin wheels before the contractions.
order=list(dict.fromkeys([L,H]+[doublewheel(n) for n in (16,17,18)]+pool))
db=load()
t=time.monotonic()
for g in order:
    G=nx.from_graph6_bytes(g)
    hs=sorted((v for v in G if G.degree(v)>=6),key=lambda v:(-G.degree(v),v))
    for h in hs:
        add_disk(db,g,h)
        save(db)
        if time.monotonic()-t>215: break
    print("parent",g,"eligible",len(hs),"completed",sum((g,h) in db["done"] for h in hs),
          "elapsed",round(time.monotonic()-t,1),flush=True)
    if time.monotonic()-t>215: break
small=inspect(db)
```
