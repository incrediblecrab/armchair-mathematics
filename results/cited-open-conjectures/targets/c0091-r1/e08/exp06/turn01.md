```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="k4sites_"))
src = r'''
import itertools as it
import numpy as np
from pathlib import Path

perms = list(it.permutations(range(4)))
pairs = list(it.permutations(range(4), 2))
pid = {p:i for i,p in enumerate(pairs)}
rev = np.array([pid[b,a] for a,b in pairs])
shape = (12,)*4
digits = np.indices(shape).reshape(4,-1)
def enc(d):
    return ((d[0]*12+d[1])*12+d[2])*12+d[3]
can = np.arange(12**4)
for p in perms:
    m = np.array([pid[p[a],p[b]] for a,b in pairs])
    can = np.minimum(can, enc(m[digits]))
reps, orb = np.unique(can, return_inverse=True)
rd = digits[:,reps].T
def count(t):
    return int(t.ravel()[reps].sum())
def orientations(t):
    return list({s.tobytes():s for p in perms for s in [t.transpose(p)]}.values())
def reverse(t):
    return t[np.ix_(rev,rev,rev,rev)]

spec = [
    ([(0,1,8),(3,9,5,10),(6,7,11)],[(0,6),(1,2,3),(2,4,5),(4,7)],(11,8,10,9)),
    ([(0,1,6),(0,1,8,2,9,4),(3,5,7,10)],[(2,3),(4,11,5),(6,7)],(10,8,9,11)),
    ([(0,6,1,7),(3,8,5,9)],[(0,4,2,1),(2,3),(4,5)],(9,8,7,6))
]
def graph(s):
    cycles,paths,ports=s
    n=max(v for w in cycles+paths for v in w)+1
    adj=[set() for _ in range(n)]
    for w in paths+[w+(w[0],) for w in cycles]:
        for a,b in zip(w,w[1:]):
            adj[a].add(b); adj[b].add(a)
    assert all(len(a)==3-(i in ports) for i,a in enumerate(adj))
    return adj,ports

def seed(s):
    adj,P=graph(s)
    n=len(adj)
    checks=[[] for _ in range(n)]
    for i,a in enumerate(adj):
        if i not in P:
            checks[max(a)].append(tuple(a))
    earlier=[[v for v in a if v<i] for i,a in enumerate(adj)]
    x=[-1]*n
    ok=np.zeros(12**4,dtype=bool)
    def visit(i,used):
        if i==n:
            ds=[[pid[x[v],e] for e in range(4) if e!=x[v]
                 and len({x[w] for w in adj[v]}|{e})==2] for v in P]
            for d in it.product(*ds):
                ok[can[enc(d)]]=True
            return
        for c in range(min(used+1,4)):
            if any(x[v]==c for v in earlier[i]): continue
            x[i]=c
            if all(len({x[a],x[b],x[d]})==2 for a,b,d in checks[i]):
                visit(i+1,max(used,c+1))
        x[i]=-1
    visit(0,0)
    return ok[can].reshape(shape)

# Each pair of sites is joined on its common edge. The Boolean product
# leaves four cross edges and two exposed ports, with both ends recorded.
def half(a,b):
    x=np.ascontiguousarray(a.transpose(3,1,2,0),dtype=np.uint8).reshape(-1,12)
    y=np.ascontiguousarray(b[rev].transpose(0,3,1,2),dtype=np.uint8).reshape(12,-1)
    return (x@y!=0).reshape((12,)*6).transpose(0,3,1,2,4,5)
def pack(h):
    rows=np.packbits(h.reshape(144,-1),axis=1)
    return [int.from_bytes(r.tobytes(),'little') for r in rows]
def left(a,b):
    return pack(half(a,b))
def right(c,d):
    h=half(c.transpose(2,0,1,3),d.transpose(2,0,1,3))
    for k in (2,3,4,5):
        h=h.take(rev,axis=k)
    return pack(h.swapaxes(3,4))
lr=(rd[:,0]*12+rd[:,1]).tolist()
rr=(rd[:,2]*12+rd[:,3]).tolist()
def product(l,r):
    hits=np.fromiter((bool(l[i]&r[j]) for i,j in zip(lr,rr)),bool,len(reps))
    return hits[orb].reshape(shape)
def compose(a,b,c,d):
    return product(left(a,b),right(c,d))
def closes(t,fifth):
    return count(t & reverse(fifth))>0
def stats(t):
    return count(t),int(t.sum())
'''
(work/"sites.py").write_text(src)
exec(src)
seeds=[seed(s) for s in spec]
np.save(work/"seeds.npy",seeds)
print("workspace",work)
print("boundary orbits",len(reps))
print("A,B,C: (orbit count, labelled count), distinct port orders",
      [(stats(t),len(orientations(t))) for t in seeds])
# Check the actual five-colour planting; do not constrain the four-tables by it.
witness=["232130324444","344344232222","1012043333","3030401111","3131210000"]
cols=[list(map(int,w)) for w in witness]
for i,k in enumerate([0,1,2,2,2]):
    adj,P=graph(spec[k])
    x=cols[i]; others=[j for j in range(5) if j!=i]
    exterior=[cols[j][spec[[0,1,2,2,2][j]][2][[h for h in range(5) if h!=j].index(i)]] for j in others]
    assert len({x[v] for v in P})==1 and len(set(exterior))==4
    for v,a in enumerate(adj):
        near={x[u] for u in a}
        if v in P: near.add(exterior[P.index(v)])
        assert x[v] not in near and len(near)==2
orders=[u for t in seeds for u in orientations(t)]
core=np.logical_and.reduce(orders)
d=compose(core,core,core,core)
print("common seed table, K4(common), common not in K4(common), K5(common):",
      stats(core),stats(d),count(core & ~d),closes(d,core))
for i,t in enumerate(seeds):
    u=compose(t,t,t,t)
    print("four identical ordered children",i,"derived",stats(u),
          "contained ordered seed tables",sum(not np.any(v & ~u) for v in orders),
          "K5 with fifth A/B/C",[closes(u,s) for s in seeds])
np.savez(work/"core.npz",core=core,derived=d)
```
