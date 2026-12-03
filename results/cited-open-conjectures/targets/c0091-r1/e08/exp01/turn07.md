```python
from itertools import permutations, product, combinations
from functools import reduce
from operator import or_
from collections import Counter
import hashlib
import numpy as np
import networkx as nx

def graph(cycles, paths):
    g = nx.Graph()
    for c in cycles: nx.add_cycle(g, c)
    for p in paths: nx.add_path(g, p)
    return g

B = graph([(0,1,6),(0,1,8,2,9,4),(3,5,7,10)], [(2,3),(4,11,5),(6,7)])
C = graph([(0,6,1,7),(3,8,5,9)], [(0,4,2,1),(2,3),(4,5)])
bp, cp = (10,8,9,11), (9,8,7,6)
tokens = list(permutations(range(4),2))
rev = [tokens.index((b,a)) for a,b in tokens]
pal = list(permutations(range(4)))
ren = [[tokens.index((p[a],p[b])) for a,b in tokens] for p in pal]

# Independent of SAT: enumerate site interiors, then choose each legal
# exterior colour independently. Retain one expanded witness per word.
def local(g, ports):
    n = len(g); c = [-1]*n
    early = [[u for u in g[v] if u<v] for v in range(n)]
    finish = [[] for _ in range(n)]
    for v in g:
        if len(g[v])==3: finish[max(g[v])].append(tuple(g[v]))
    raw = {}
    def dfs(v, mx):
        if v==n:
            opts = [[a for a in range(4) if a!=c[u] and
                     len({c[t] for t in g[u]}|{a})==2] for u in ports]
            assert all(len(q)==2 for q in opts)
            model = tuple(c)
            for ext in product(*opts):
                w = tuple(tokens.index((c[u],a)) for u,a in zip(ports,ext))
                raw.setdefault(w,model)
            return
        for a in range(min(3,mx+1)+1):
            if any(c[u]==a for u in early[v]): continue
            c[v]=a
            if all(len({c[i],c[j],c[k]})==2 for i,j,k in finish[v]):
                dfs(v+1,max(mx,a))
        c[v]=-1
    dfs(0,-1)
    model = {}
    for w,c in raw.items():
        for p,z in zip(pal,ren):
            u = tuple(z[t] for t in w)
            if u not in model: model[u] = tuple(p[a] for a in c)
    F = np.zeros((12,12,12),dtype=np.int32)
    for (t,a,b,d),c in model.items():
        F[a,b,d] |= 1<<rev[t]  # exposed pair oriented from A to this site
    return F,model

FB,MB = local(B,bp)
FC,MC = local(C,cp)
print("labelled local boundary words B,C",len(MB),len(MC),flush=True)

# Fix the colours at all six edges between the four retained sites.
# This leaves a Cartesian product of four independently attainable sets.
# x is in edge order BC1,BC2,BC3,C1C2,C1C3,C2C3, oriented left to right.
x = np.zeros((6,12**5),dtype=np.int32)
x[1:] = np.indices((12,)*5,dtype=np.int32).reshape(5,-1)
rv = np.asarray(rev)
def rows(x):
    a,b,c,d,e,f=x
    return [(a,b,c),(rv[a],d,e),(rv[b],rv[d],f),(rv[c],rv[e],rv[f])]
masks = np.stack([F[row] for F,row in zip([FB,FC,FC,FC],rows(x))],axis=1)
pc = np.array([i.bit_count() for i in range(4096)])
prodsize = pc[masks].prod(axis=1)
print("largest fixed labelled rectangle",int(prodsize.max()),"of",12**4,flush=True)
distinct, ix = np.unique(masks,axis=0,return_index=True)

# Cover the 868 canonical outer words by palette orbits of rectangles.
def canonical(w):
    used={}
    return tuple(tokens.index(tuple(used.setdefault(a,len(used)) for a in tokens[t])) for t in w)
W = sorted({canonical(w) for w in product(range(12),repeat=4)})
assert len(W)==868
ALL=(1<<len(W))-1
atom=[[sum(1<<j for j,w in enumerate(W) if w[i]==t) for t in range(12)] for i in range(4)]
occ=[[0]*4096 for _ in range(4)]
for i in range(4):
    for m in range(1,4096):
        b=m&-m; occ[i][m]=occ[i][m^b]|atom[i][b.bit_length()-1]
transform=[[0]*4096 for _ in pal]
for z,T in zip(ren,transform):
    for m in range(1,4096):
        b=m&-m; T[m]=T[m^b]|(1<<z[b.bit_length()-1])
pool={}
for u in ix[np.argsort(-prodsize[ix])]:
    if not prodsize[u]: break
    a,b,c,d=map(int,masks[u])
    cover=reduce(or_,(occ[0][T[a]]&occ[1][T[b]]&occ[2][T[c]]&occ[3][T[d]] for T in transform))
    pool.setdefault(cover,int(u))
    if cover==ALL: break
assert reduce(or_,pool,0)==ALL
left=ALL; chosen=[]
while left:
    best=max(pool,key=lambda cover:(cover&left).bit_count())
    chosen.append((pool[best],best.bit_count(),(best&left).bit_count()))
    left &= ~best
print("rectangles in verified cover modulo a single common palette permutation:",len(chosen))
for u,total,gain in chosen:
    cross=tuple(map(int,x[:,u])); row=rows(cross); digest=hashlib.sha256()
    for j,(g,p,models) in enumerate([(B,bp,MB)]+[(C,cp,MC)]*3):
        for t in range(12):
            if not (int(masks[u,j])>>t)&1: continue
            w=(rev[t],)+tuple(row[j]); c=models[w]
            assert all(c[a]!=c[b] for a,b in g.edges)
            for v in g:
                s={c[i] for i in g[v]}
                if v in p:
                    own,ext=tokens[w[p.index(v)]]
                    assert own==c[v] and ext!=own
                    s.add(ext)
                assert len(s)==2
            digest.update(bytes(c))
    print("cross",['%d%d'%tokens[t] for t in cross],"exposed masks",
          [format(int(m),'03x') for m in masks[u]],"orbit covers",total,"new",gain,
          "local witness digest",digest.hexdigest())
```


