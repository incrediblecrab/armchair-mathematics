```python
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
from collections import Counter
from math import lcm
from tempfile import NamedTemporaryFile

# Construct both parabolic actions of G2(4) on the split Cayley hexagon.
# Coordinates are u1,u2,u3,v1,v2,v3 in the split octonions of trace
# zero modulo scalars. GF(4) uses a^2=a+1, represented by 2^2=3.
mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=int)
inv = np.array([0,1,3,2])
sh = 2*np.arange(6)
V = (np.arange(4096)[:,None] >> sh) & 3
first = V[np.arange(4096),np.argmax(V != 0,axis=1)]
normal = (mul[V,inv[first,None]] << sh).sum(axis=1)
pts = np.flatnonzero((normal == np.arange(4096)) & (normal != 0))
idx = np.full(4096,-1)
idx[pts] = np.arange(len(pts))
P = V[pts]
gens = []
for k in range(5):
    Q = P.copy()
    if k == 0:
        Q = Q[:,[2,0,1,5,3,4]]
    elif k in (1,2):
        Q[:,0] ^= mul[k,P[:,1]]
        Q[:,4] ^= mul[k,P[:,3]]
    elif k == 3:
        Q[:,0] ^= P[:,3]
        Q[:,5] ^= P[:,1]
        Q[:,4] ^= P[:,2]
    else:
        Q = Q[:,[3,4,5,0,1,2]]
    g = idx[normal[(Q << sh).sum(axis=1)]]
    assert len(set(g)) == 1365
    gens.append(g)

def orbit(S, gs, cap):
    S = tuple(sorted(S))
    obj, pos = [S], {S:0}
    for obj0 in obj:
        a = np.array(obj0)
        for g in gs:
            b = tuple(np.sort(g[a]).tolist())
            if b not in pos:
                if len(obj) == cap:
                    return None
                pos[b] = len(obj)
                obj.append(b)
    return obj, pos

def induced(obj,pos,g):
    return np.array([pos[tuple(np.sort(g[list(s)]).tolist())] for s in obj])

seedline = [idx[normal[1 ^ (t<<8)]] for t in range(4)] + [idx[1<<8]]
lines, li = orbit(seedline,gens,1365)
assert len(lines) == 1365
lgens = [induced(lines,li,g) for g in gens]
gs = [np.r_[g,1365+h] for g,h in zip(gens,lgens)]
eye = np.arange(2730)
def order(g):
    seen = bytearray(len(g))
    n = 1
    for i in range(len(g)//2):
        if not seen[i]:
            j = i
            k = 0
            while not seen[j]:
                seen[j] = 1
                j = g[j]
                k += 1
            n = lcm(n,k)
    return n

def power(g,n):
    h = np.arange(len(g))
    while n:
        if n&1:
            h = g[h]
        n //= 2
        g = g[g]
    return h

def parts(a,b):
    graph = coo_matrix((np.ones(5460,dtype=np.int8),
                       (np.tile(eye,2),np.r_[a,b])),shape=(2730,2730))
    _, labels = connected_components(graph,directed=False)
    return [np.flatnonzero(labels == i) for i in range(labels.max()+1)]

rng = np.random.default_rng(1782)
pool = {2:[],7:[]}
for step in range(6000):
    w = rng.integers(5,size=64).tolist()
    h = eye
    for i in w:
        h = gs[i][h]
    n = order(h)
    for p, target in ((2,110),(7,32)):
        if n%p == 0 and len(pool[p]) < target:
            pool[p].append((power(h,n//p), ''.join(map(str,w)), n//p))
    if len(pool[2]) >= 110 and len(pool[7]) >= 32:
        break
print("parabolic degrees, order-2/order-7 pools:",len(pts),len(lines),
      len(pool[2]),len(pool[7]),flush=True)

def find_blocks():
    for a,wa,ea in pool[2]:
        for b,wb,eb in pool[7]:
            for S in parts(a,b):
                if len(S) != 315:
                    continue
                side = int(S[0] >= 1365)
                U = S - side*1365
                ks = [lgens,gens][side == 0]
                res = orbit(U,ks,416)
                if res is None or len(res[0]) != 416:
                    continue
                blocks, bi = res
                aa,bb = (x[1365*side:1365*(side+1)]-1365*side for x in (a,b))
                ja,jb = (induced(blocks,bi,x) for x in (aa,bb))
                gr = coo_matrix((np.ones(832),(np.tile(np.arange(416),2),np.r_[ja,jb])),
                                shape=(416,416))
                _,lab = connected_components(gr,directed=False)
                o = np.flatnonzero(np.bincount(lab)==100)
                if len(o)==1:
                    return side,ks,blocks,bi,np.flatnonzero(lab==o[0]),(wa,ea,wb,eb)
    raise RuntimeError("no index-416 block system with required suborbit found")

side,ks,blocks,bi,near,recipe = find_blocks()
print("315-subsets on side",side,"(0=points,1=lines); generating words/powers:",recipe,
      flush=True)
bs = [induced(blocks,bi,g) for g in ks]
AA = np.zeros((416,416),dtype=np.int16)
AA[0,near] = 1
queue = [0]
seen = {0}
for i in queue:
    for s in bs:
        j = s[i]
        if j not in seen:
            seen.add(j)
            queue.append(j)
            AA[j,s[np.flatnonzero(AA[i])]] = 1
assert len(seen)==416 and np.array_equal(AA,AA.T)
AB = np.zeros((416,1365),dtype=np.int16)
AB[np.arange(416)[:,None],np.array(blocks)] = 1
inc = coo_matrix((np.ones(6825,dtype=np.int16),
                  (np.repeat(np.arange(1365),5),np.array(lines).ravel())),
                  shape=(1365,1365)).tocsr()
col = (inc @ inc.T if side else inc.T @ inc).tocsr()
col.setdiag(0)
col.eliminate_zeros()
BB = ((col @ col).toarray() > 0) & (col.toarray()==0)
np.fill_diagonal(BB,False)
adj = np.zeros((1782,1782),dtype=np.int16)
adj[0,1:417] = adj[1:417,0] = 1
adj[1:417,1:417] = AA
adj[1:417,417:] = AB
adj[417:,1:417] = AB.T
adj[417:,417:] = BB
assert np.all(adj.sum(axis=1)==416)
from scipy.sparse import csr_matrix
M = csr_matrix(adj)
sq = (M @ M).toarray()
print("common-neighbor checks:",np.unique(np.diag(sq)),
      np.unique(sq[adj==1]),np.unique(sq[(adj==0)&(~np.eye(1782,dtype=bool))]),flush=True)
hg = np.array([np.r_[0,1+b,417+k] for b,k in zip(bs,ks)])
assert all(np.array_equal(adj,adj[np.ix_(h,h)]) for h in hg)
assert np.all(sq == 96 + 4*adj + 320*np.eye(1782,dtype=np.int16))
with NamedTemporaryFile(prefix="suz1782_",suffix=".npz",delete=False) as out:
    np.savez_compressed(out,adj=adj.astype(np.uint8),hg=hg.astype(np.int16))
    print("verified Suzuki graph and stabilizer generators:",out.name)
```
