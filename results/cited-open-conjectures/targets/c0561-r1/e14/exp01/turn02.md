```python
import itertools, math, random, time
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = time.monotonic()
deadline = start + 274
def indices(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def subsets(x):
    a = [0]
    for j in indices(x):
        a += [v | (1 << j) for v in a]
    return np.array(a, dtype=np.int32)

k, d = 7, 9
edges = list(itertools.combinations(range(k), 2))
n = len(edges)
full = (1 << n) - 1
target = math.comb(n, d) + 1
eb = {e: 1 << i for i,e in enumerate(edges)}
maps = np.array([[eb[tuple(sorted((p[i],p[j])))] for i,j in edges]
                 for p in itertools.permutations(range(k))],np.int32).T
tabs = []
for j in range(0,n,7):
    tab = np.zeros((128,maps.shape[1]),np.int32)
    for x in range(1,128):
        b = x & -x
        tab[x] = tab[x^b] | maps[j+b.bit_length()-1]
    tabs.append(tab)
ids = np.full(1 << n,-1,np.int16)
rep, weights = [], []
for s in range(1 << n):
    if ids[s] != -1:
        continue
    orbit = np.unique(tabs[0][s&127] | tabs[1][(s>>7)&127] | tabs[2][s>>14])
    assert orbit[0] == s
    ids[orbit] = len(rep)
    rep.append(s)
    weights.append(len(orbit))
m = len(rep)
assert m == 1044 and sum(weights) == 1 << n
U = (1 << m) - 1
wn = np.array(weights,np.int32)
rank = np.array([s.bit_count() for s in rep])
neg = ids[full ^ np.array(rep)]
assert np.array_equal(neg[neg], np.arange(m))
def pack(flags):
    return int.from_bytes(np.packbits(flags,bitorder="little").tobytes(),"little")
def flags(mask):
    return np.unpackbits(np.frombuffer(mask.to_bytes((m+7)//8,"little"),np.uint8),
                         bitorder="little")[:m]
planes = [pack((wn >> i) & 1) for i in range(max(weights).bit_length())]
def mass(x):
    return sum(((x & p).bit_count() << i) for i,p in enumerate(planes))
middle = [pack(rank == r) for r in (10,11)]

src,sink = 2*m,2*m+1
inf = (1 << n) + 1
arcs = [(src,i,1) for i in range(m)] + [(m+i,sink,1) for i in range(m)]
for i,s in enumerate(rep):
    arcs.append((m+i,i,inf))
    arcs.extend((j,m+i,inf) for j in {int(ids[s^(1<<e)]) for e in indices(s)})
r,c,v = zip(*arcs)
net = csr_matrix((np.array(v,np.int32),(r,c)),shape=(sink+1,sink+1))
net.sort_indices()
leftpos = np.arange(net.indptr[src],net.indptr[src+1])
rightpos = np.array([net.indptr[m+i+1]-1 for i in range(m)])
assert np.all(net.indices[rightpos] == sink)
stats = Counter()

def width(H, extract=False):
    stats["flows"] += 1
    h = flags(H)
    w = wn*h
    net.data[leftpos] = net.data[rightpos] = w
    flow = maximum_flow(net,src,sink,method="dinic")
    value = int(w.sum())-int(flow.flow_value)
    if not extract or value < target:
        return value,0
    residual = net-flow.flow
    residual.eliminate_zeros()
    reach = np.zeros(sink+1,bool)
    reach[breadth_first_order(residual,src,directed=True,return_predecessors=False)] = True
    A = pack(reach[:m] & ~reach[m:2*m] & (h != 0))
    assert mass(A) == value
    return value,A

Slist = [s for s in rep if s.bit_count() == d+1]
random.Random(210907).shuffle(Slist)
Slist.sort(key=lambda s: -weights[int(ids[s])])
print("K7 classes",m,"10-edge types",len(Slist),"root width",width(U)[0],
      "target",target,flush=True)

rawrows, allowed, root_cache = {},{},{}
def row(s):
    if s not in rawrows:
        ts = subsets(s)
        outside = subsets(full ^ s)
        f = np.zeros(m,np.uint8)
        ds = []
        for t in ts:
            f.fill(0)
            f[ids[outside | t]] = 1
            ds.append(pack(f))
        rawrows[s] = {D:(ds[-1-i],int(ts[i])) for i,D in enumerate(ds)}
    return rawrows[s]

class Budget(Exception):
    pass

def prepare(s):
    row_s = row(s)
    ok = []
    for D in sorted(row_s,key=int.bit_count):
        if time.monotonic() > deadline:
            raise Budget
        if any(D&E == E for E in ok):
            continue
        Db = row_s[D][0]
        key = min(D,Db)
        if key not in root_cache:
            H = U ^ D
            root_cache[key] = (any(mass(H & layer) >= target for layer in middle)
                               or width(H)[0] >= target)
        if root_cache[key]:
            ok.append(D)
    allowed[s] = tuple((D,row_s[D][0]) for D in ok)
    print("prepared",len(allowed),"S",hex(s),"orbit",weights[int(ids[s])],
          "distinct trace deletions",len(row_s),"minimal live",len(ok),
          "elapsed",round(time.monotonic()-start,1),flush=True)

def options(H,A,s):
    opts = allowed[s]
    if any(not (D&A) for D,_ in opts):
        return None
    children = {}
    for D,Db in opts:
        children[D&H] = Db
    minimal = []
    for D in sorted(children,key=int.bit_count):
        if not any((D&E)==E for E in minimal):
            minimal.append(D)
    losses = [mass(D&A) for D in minimal]
    score = (len(minimal),-min(losses,default=0),-sum(losses))
    return score,[(D,children[D]) for D in minimal]

def certificate(A,w):
    selected = [rep[i] for i in indices(A)]
    assert sum(weights[i] for i in indices(A)) == w >= target
    a = flags(A)
    for s in selected:
        assert not np.any(a[ids[subsets(s)[:-1]]])
    labelled = np.flatnonzero(a[ids])
    assert len(labelled) == w
    missing = []
    for s in sorted(Slist):
        traces = set(np.unique(labelled & s).tolist())
        t = next(int(t) for t in subsets(s) if int(t) not in traces)
        missing.append((s,t))
    print("HIT; lexicographic edges, bit 0 first; representative masks",selected,
          "weight sum",w,"missing (S,T)",missing,flush=True)

todo = [(U,U,0)]
visited = set()
hit = False
try:
    while todo:
        if time.monotonic() > deadline:
            break
        H,Hb,depth = todo.pop()
        key = min(H,Hb)
        if key in visited:
            stats["duplicate"] += 1
            continue
        value,A = width(H,True)
        if value < target:
            visited.add(key)
            stats["width_prune"] += 1
            continue
        best = None
        for s in allowed:
            ans = options(H,A,s)
            if ans is not None and (best is None or ans[0] < best[0]):
                best = ans
        if best is None:
            for s in Slist:
                if s in allowed:
                    continue
                if any(not (D&A) for D in row(s)):
                    continue
                try:
                    prepare(s)
                except Budget:
                    todo.append((H,Hb,depth))
                    raise
                best = options(H,A,s)
                assert best is not None
                break
        if best is None:
            certificate(A,value)
            hit = True
            break
        visited.add(key)
        stats["branch"] += 1
        stats["max_branch_depth"] = max(stats["max_branch_depth"],depth)
        for D,Db in best[1]:
            child = H & ~D
            assert child != H
            todo.append((child,Hb & ~Db,depth+1))
except Budget:
    pass
print("K7", "HIT" if hit else ("EXHAUSTED" if not todo else "PARTIAL"),
      "pending",len(todo),"unique processed",len(visited),"prepared rows",len(allowed),
      "root option histogram",sorted(Counter(map(len,allowed.values())).items()),
      "statistics",dict(stats),"seconds",round(time.monotonic()-start,2),flush=True)
```
