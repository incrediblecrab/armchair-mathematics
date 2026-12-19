```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def path(H, k, starts=None):
    def dfs(v, blocked, left):
        if left == 1:
            return (v,)
        for w in bits(H[v] & ~blocked):
            p = dfs(w, blocked | H[v] | (1 << v), left - 1)
            if p is not None:
                return (v,) + p
    for v in range(len(H)) if starts is None else starts:
        p = dfs(v, 0, k)
        if p is not None:
            return p

def connected(H):
    seen = 1
    while True:
        t = seen
        for i in bits(seen):
            t |= H[i]
        if t == seen:
            return t == (1 << len(H)) - 1
        seen = t

def game(H, k, rob=None):
    n = len(H)
    full = (1 << n) - 1 if rob is None else rob
    cl = [z | (1 << i) for i, z in enumerate(H)]
    lists = [list(bits(z)) for z in cl]
    width = max(map(len, lists))
    nb = np.array([a + [a[0]] * (width-len(a)) for a in lists], dtype=np.intp)
    tabs = []
    for h in range(0,n,8):
        tab = [0]*256
        for s in range(1,256):
            b = s & -s
            i = h + b.bit_length()-1
            tab[s] = tab[s^b] | (cl[i] & full if i<n else 0)
        tabs.append(np.array(tab, dtype=np.uint32))
    shape = (n,)*k
    safe = np.full(shape, full, dtype=np.uint32)
    for i in range(k):
        dims = [1]*k
        dims[i] = n
        safe &= ~np.asarray(cl, dtype=np.uint32).reshape(dims)
    E = safe.copy()
    rounds = 0
    while True:
        ret = np.zeros_like(E)
        for h,tab in enumerate(tabs):
            ret |= tab[(E >> (8*h)) & 255]
        for j in range(k):
            ret = np.bitwise_and.reduce(np.take(ret,nb,axis=j),axis=j+1)
        ret &= safe
        if np.array_equal(ret,E):
            assert not E.any() or np.all(E)
            return sum(int(z).bit_count() for z in E.flat), rounds
        E = ret
        rounds += 1

def nxg(H):
    g = nx.empty_graph(len(H))
    g.add_edges_from((i,j) for i,row in enumerate(H) for j in bits(row) if i<j)
    return g

def is_rigid(g):
    it = nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()
    next(it)
    return next(it,None) is None

def g6(H):
    return nx.to_graph6_bytes(nxg(H), header=False).strip().decode()

Q = tuple(sum(1 << (i^d) for d in (1,2,4,8,15)) for i in range(16))
U = (1<<16)-1
grp = []
for p in permutations(range(5)):
    perm = [sum(1<<p[j] for j in bits(i)) for i in range(16)]
    perm = [min(z,z^31) for z in perm]
    grp.extend(tuple(1<<(z^s) for z in perm) for s in range(16))

def delete(H, mask):
    L = list(bits(((1<<len(H))-1) ^ mask))
    return tuple(sum(1<<j for j,v in enumerate(L) if H[u]>>v&1) for u in L)

P = list(combinations(range(5),2))
P = tuple(sum(1<<j for j,w in enumerate(P) if not set(v).intersection(w)) for v in P)
cores = [(P,"Petersen")]
seen = set()
counts = Counter()
for d in range(7):
    for D in combinations(range(16),d):
        mask = sum(1<<i for i in D)
        if mask in seen:
            continue
        seen.update(sum(g[i] for i in D) for g in grp)
        H = delete(Q,mask)
        if not connected(H):
            counts[d,"disconnected"] += 1
            continue
        states,r = game(H,2)
        if not states:
            counts[d,"two-win"] += 1
            continue
        assert path(H,6) is None and game(H,3)[0] == 0
        counts[d,"three-cop"] += 1
        cores.append((H,"Q minus "+str(D)))
print("Clebsch deletion-set orbit census, d=0..6:", sorted(counts.items()))
print("3-cop base cores:", [(s,len(H)) for H,s in cores], flush=True)

# Try every single edge toggle on the certified base cores, then one
# further toggle on up to 30 nonisomorphic three-cop offspring.
def toggle(H,i,j):
    L = list(H)
    L[i] ^= 1<<j
    L[j] ^= 1<<i
    return tuple(L)

known = {}
bank = []
rigid = []
nonend = []
def record(H,desc):
    g = nxg(H)
    key = (len(H),tuple(sorted(dict(g.degree()).values())),
           sum(nx.triangles(g).values()))
    gs = known.setdefault(key,[])
    if any(nx.is_isomorphic(g,h) for h in gs):
        return False
    gs.append(g)
    bank.append((H,desc))
    if is_rigid(g):
        rigid.append((g6(H),desc))
    roots = [v for v in range(len(H)) if path(H,5,[v]) is None]
    if roots:
        nonend.append((g6(H),desc,roots))
    return True

for H,s in cores:
    record(H,s)
layer = bank[:]
for depth in (1,2):
    old = len(bank)
    cnt = Counter()
    seenH = set()
    for H,s in layer:
        for i,j in combinations(range(len(H)),2):
            J = toggle(H,i,j)
            if J in seenH:
                continue
            seenH.add(J)
            if not connected(J) or path(J,6) is not None:
                continue
            cnt["connected P6-free labeled"] += 1
            if game(J,2)[0] == 0:
                continue
            cnt["two-cop evasion labeled"] += 1
            if record(J,s+" xor "+str((i,j))):
                assert game(J,3)[0] == 0
                cnt["new 3-cop isotypes"] += 1
    layer = bank[old:old+30]
    print("depth",depth,dict(cnt),"rigid total",len(rigid),
          "nonend total",len(nonend),flush=True)
print("rigid graph6/provenance:",rigid[:16])
print("3-cop graphs with a non-P5-endpoint:",nonend[:10])
print("sample nonisomorphic 3-cop cores:",[(g6(H),s) for H,s in bank[-12:]])
```
