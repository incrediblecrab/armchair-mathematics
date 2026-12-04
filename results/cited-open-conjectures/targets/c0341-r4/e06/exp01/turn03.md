```python
from collections import Counter
from itertools import combinations
from random import Random
import numpy as np
import networkx as nx

M = np.array([m for m in range(8192) if not m & ((m << 1) | (m >> 12))], dtype=np.int32)
idx = np.full(8192, -1, dtype=np.int32)
idx[M] = np.arange(len(M))
assert len(M) == 521

def faces(G):
    ok, emb = nx.check_planarity(G)
    assert ok
    seen, ans = set(), []
    for u in emb:
        for v in emb[u]:
            if (u,v) not in seen:
                f = tuple(emb.traverse_face(u,v,seen))
                ans.append(min(p[i:]+p[:i] for p in (f,f[::-1]) for i in range(len(f))))
    return sorted(ans)

H = nx.cycle_graph(4)
for s in (0,1):
    u,v,w,a,b,c = range(len(H),len(H)+6)
    H.add_nodes_from((u,v,w,a,b,c))
    H.add_edges_from(((s+2,u),(s+2,v),(u,a),(v,a),(w,b),(w,c),(a,b),(a,c)))
    for i,j,L in ((u,v,11),(b,c,11),(s,w,7)):
        nx.add_path(H,[i,*range(len(H),len(H)+L-1),j])
rim = faces(H)[0]
rename = {v:rim[(i+6)%13] for i,v in enumerate(rim)}
rename.update({u:68+i for i,u in enumerate(sorted(set(H)-set(rim)))})
D = nx.compose(H,nx.relabel_nodes(H,rename))
F = faces(D)
assert len(D)==123 and len(F)==22 and all(len(set(f))==len(f)==13 for f in F)

# Joint outside optimum, indexed [mask on g, mask on f]. For incompatible
# mask pairs the penalty puts the result below every feasible optimum.
def outside(G,f,g=()):
    fp = {v:i for i,v in enumerate(f)}
    gp = {v:i for i,v in enumerate(g)}
    pen = 1000
    factors = []
    for u in G:
        z = np.array([[0],[1]],dtype=np.int32)
        if u in fp:
            z = z - pen * (np.arange(2)[:,None] != ((M >> fp[u]) & 1))
        factors.append(((u,),z))
    edge = np.array([[0,0],[0,-pen]],dtype=np.int32)[:,:,None]
    for u,v in G.edges:
        factors.append((tuple(sorted((u,v))),edge))
    adj = {v:set(G[v]) for v in G}
    todo = set(G)-set(g)
    while todo:
        u = min(todo,key=lambda v:(len(adj[v]),v))
        todo.remove(u)
        ns = adj.pop(u)
        for v in ns:
            adj[v].remove(u)
            adj[v].update(ns-{v})
        use = [(s,z) for s,z in factors if u in s]
        factors = [(s,z) for s,z in factors if u not in s]
        scope = sorted(set.union(*(set(s) for s,z in use)))
        t = sum(z.reshape(tuple(2 if v in s else 1 for v in scope)+(-1,)) for s,z in use)
        factors.append((tuple(v for v in scope if v!=u),t.max(axis=scope.index(u))))
    return sum(z[tuple((M>>gp[v])&1 for v in s)] if s else z for s,z in factors)

B = np.stack([outside(D,f) for f in F]).astype(np.int16)
assert B.shape==(22,521) and np.all(B.max(axis=1)==56)
fi,gi = max(combinations(range(22),2),
            key=lambda ij:(min(nx.shortest_path_length(D,u,v) for u in F[ij[0]] for v in F[ij[1]]),ij))
J = outside(D,F[fi],F[gi]).astype(np.int16)
assert J.shape==(521,521) and np.array_equal(J.max(axis=0),B[fi]) and np.array_equal(J.max(axis=1),B[gi])
print("joint base faces:",fi,gi,"feasible mask pairs:",int((J>=0).sum()),flush=True)

def lengths(t):
    a,b,c = t
    return (c-b,13-c+a,b-a)

P = [t for t in combinations(range(13),3) if sum(n%2 for n in lengths(t))==1]
def simple(t):
    lut = []
    for mask in range(8):
        vals = []
        for h in (0,1):
            pairs = [(L,(mask>>j)&1) for j,L in enumerate(lengths(t))]
            if any(L==1 and h==s==1 for L,s in pairs):
                continue
            vals.append(h+sum((L-s-h)//2 for L,s in pairs))
        lut.append(max(vals)-5)
    return np.array(lut,dtype=np.int8)

def code(ms,verts):
    return sum(((ms>>u)&1)<<i for i,u in enumerate(verts))

reps, aliases, multiplicity = [], [], []
lookup = {}
for t in P:
    lut = simple(t)
    key = lut[code(M,t)].tobytes()
    if key not in lookup:
        lookup[key] = len(reps)
        reps.append((t,lut))
        multiplicity.append(0)
    j = lookup[key]
    aliases.append(j)
    multiplicity[j] += 1
assert (len(P),len(reps))==(195,143)

def install(G,face,t):
    h = max(G)+1
    G.add_node(h)
    arms = []
    for a,L in zip(t,lengths(t)):
        first = max(G)+1
        path = [face[a],*range(first,first+L-1),h]
        nx.add_path(G,path)
        arms.append(path)
    child = []
    for i in range(3):
        j = (i+1)%3
        arc = [face[(t[i]+s)%13] for s in range((t[j]-t[i])%13+1)]
        child.append(tuple(arc+arms[j][1:]+arms[i][-2:0:-1]))
    assert all(len(f)==len(set(f))==13 for f in child)
    return child

trans = {}
for d in (-1,1):
    for r in range(13):
        v = tuple((r+d*i)%13 for i in range(13))
        trans[v] = idx[code(M,v)]
rng = Random(260307)
alltabs = {2:Counter(),4:Counter()}
covered = set()
shapes = 0
for root in P:
    if root in covered:
        continue
    orbit = {}
    for v,perm in trans.items():
        dest = tuple(sorted(v[a] for a in root))
        orbit.setdefault(dest,perm)
    covered.update(orbit)
    shapes += 1
    G = nx.cycle_graph(13)
    child = install(G,tuple(range(13)),root)
    assert len(G)==24
    x = np.arange(2048,dtype=np.int32)<<13
    for u,v in G.edges:
        if min(u,v)>=13:
            x = x[(((x>>u)&(x>>v))&1)==0]
    legal = np.ones((len(M),len(x)),dtype=bool)
    for u,v in G.edges:
        u,v = sorted((u,v))
        if u<13<=v:
            legal &= (((M[:,None]>>u)&(x[None,:]>>v)&1)==0)
    parent = np.where(legal,[int(i).bit_count()-5 for i in x],-90).astype(np.int8)
    gains = []
    local = {2:Counter(),4:Counter()}
    for f in child:
        rows = []
        for j,(t,lut) in enumerate(reps):
            a = tuple(f[i] for i in t)
            gain = lut[code(M,a)[:,None] | code(x,a)[None,:]]
            rows.append(gain)
            local[2][(parent+gain).max(axis=1).tobytes()] += multiplicity[j]
        gains.append(rows)
    for q in rng.sample(range(195**3),96):
        ids = [(q//195**i)%195 for i in range(3)]
        tab = (parent+gains[0][aliases[ids[0]]]+gains[1][aliases[ids[1]]]+gains[2][aliases[ids[2]]]).max(axis=1)
        local[4][tab.tobytes()] += 1
        if shapes==1 and sum(local[4].values())==1:
            check = G.copy()
            for face,j in zip(child,ids):
                install(check,face,P[j])
            direct = outside(check,tuple(range(13)))-np.array([int(m).bit_count() for m in M])-20
            assert np.array_equal(tab,direct)
            print("independent 521-entry check: root",root,"child triples",[P[j] for j in ids],flush=True)
    for n in (2,4):
        for k,w in local[n].items():
            z = np.frombuffer(k,dtype=np.int8)
            for perm in orbit.values():
                alltabs[n][z[perm].tobytes()] += w
assert shapes==9 and covered==set(P)
assert sum(alltabs[2].values())==195*3*195 and sum(alltabs[4].values())==195*96

selected = {}
for n,count in alltabs.items():
    keys = sorted(count)
    hist = Counter()
    for i in range(0,len(keys),64):
        block = keys[i:i+64]
        z = np.frombuffer(b''.join(block),dtype=np.int8).reshape(-1,521)
        maxima = (B[None,:,:]+z[:,None,:]).max(axis=2)+5*n
        ws = np.array([count[k] for k in block],dtype=np.int64)
        for v in np.unique(maxima):
            hist[int(v)] += int(ws @ (maxima==v).sum(axis=1))
    print("depth-two t, ordered placements per face, distinct tables, exact alpha histogram over 22 faces:",
          n,sum(count.values()),len(keys),sorted(hist.items()),flush=True)
    sub = [keys[i] for i in np.linspace(0,len(keys)-1,min(192,len(keys)),dtype=int)]
    selected[n] = np.frombuffer(b''.join(sub),dtype=np.int8).reshape(-1,521)

for n,m in ((2,2),(2,4),(4,4)):
    hist = Counter()
    for x in selected[n]:
        joint = (J + x[None,:]).max(axis=1)
        vals = (joint[None,:]+selected[m]).max(axis=1)+5*(n+m)
        hist.update(map(int,vals))
    print("two distinct base faces; insertions, exact alpha histogram:",(n,m),sorted(hist.items()),flush=True)
```
