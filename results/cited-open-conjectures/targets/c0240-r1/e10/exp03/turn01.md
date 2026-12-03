```python
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y - 1) & x

def solve(n, D, anchor):
    start = monotonic()
    H = list(dict.fromkeys(sum(1 << ((d+h) % n) for d in D) for h in range(n)))
    point = [sum(1 << j for j, h in enumerate(H) if h >> i & 1) for i in range(n)]
    def hosts(x):
        m = (1 << len(H)) - 1
        for i in bits(x):
            m &= point[i]
        return m

    a = sum(1 << i for i in anchor)
    am = hosts(a)
    shifts = list(bits(am))
    assert len(shifts) == 3 and len(H) == n
    pool = set().union(*(set(subsets(H[i])) for i in shifts))
    masks = {x: hosts(x) for x in pool}
    counts = Counter(masks.values())
    parts = [[], [], []]
    for m, w in sorted(counts.items()):
        if m.bit_count() >= 3:
            j = next(j for j, h in enumerate(shifts) if m >> h & 1)
            parts[j].append((m, w))
    print("anchor shifts", shifts, "pool", len(pool),
          "omissions by host count", sorted(Counter(m.bit_count() for m in masks.values()).items()),
          "first-host parts (classes,weight)", [(len(p), sum(w for m,w in p)) for p in parts],
          flush=True)

    A, B, C = sorted(parts, key=len)
    O = B + C
    nb, no = len(B), len(O)
    full = (1 << no) - 1
    weights = [w for m,w in O]
    src, sink = no, no+1
    rows, cols, data = [], [], []
    def edge(u,v,c):
        rows.append(u); cols.append(v); data.append(c)
    for i, (m,w) in enumerate(B):
        edge(src,i,w)
        for j, (q,_) in enumerate(C, nb):
            if not (m & q):
                edge(i,j,len(pool)+1)
    for j, (_,w) in enumerate(C, nb):
        edge(j,sink,w)
    G = csr_matrix((np.array(data,dtype=np.int32),(rows,cols)), shape=(no+2,no+2))
    loc = {(u,int(G.indices[k])): k for u in range(no+2)
           for k in range(G.indptr[u],G.indptr[u+1])}
    positions = [loc[src,i] if i < nb else loc[i,sink] for i in range(no)]

    @lru_cache(maxsize=50000)
    def complete(r):
        total = 0
        for i,w in enumerate(weights):
            cap = w if r >> i & 1 else 0
            G.data[positions[i]] = cap
            total += cap
        if not (r & ((1 << nb)-1)) or not (r >> nb):
            return total, r
        flow = maximum_flow(G,src,sink)
        residual = G - flow.flow
        residual.eliminate_zeros()
        reach = set(map(int,breadth_first_order(residual,src,return_predecessors=False)))
        keep = sum(1 << i for i in bits(r) if (i in reach) == (i < nb))
        opt = total - int(flow.flow_value)
        assert sum(weights[i] for i in bits(keep)) == opt
        return opt, keep

    grouped = defaultdict(list)
    for m,w in A:
        conflict = sum(1 << i for i,(q,_) in enumerate(O) if not (m & q))
        grouped[conflict].append((m,w))
    items = sorted(((c,sum(w for _,w in g),g) for c,g in grouped.items()),
                   key=lambda z: (-z[1],-z[0].bit_count(),z[0]))
    k = len(items)
    suffix = [0]*(k+1)
    for i in reversed(range(k)):
        suffix[i] = suffix[i+1]+items[i][1]
    print("smallest-part distinct conflict neighborhoods",k,flush=True)
    best = -1
    witness = None
    def update(value,p,q):
        nonlocal best,witness
        if value > best:
            best,witness = value,(p,q)
    def evaluate(p,r):
        v,q = complete(r)
        p |= sum(1 << j for j,(c,_,_) in enumerate(items) if not c & q)
        update(v+sum(items[j][1] for j in bits(p)),p,q)
        return v

    allconf = 0
    for c,_,_ in items:
        allconf |= c
    evaluate((1 << k)-1,full & ~allconf)
    seen = {}
    nodes = 0
    def search(i,p,gain,r):
        nonlocal nodes
        nodes += 1
        if nodes % 256 == 0 and monotonic()-start > 230:
            raise TimeoutError
        while i < k and not (items[i][0] & r):
            p |= 1 << i
            gain += items[i][1]
            i += 1
        if seen.get((i,r),-1) >= gain:
            return
        seen[i,r] = gain
        v = evaluate(p,r)
        if gain+suffix[i]+v <= best or i == k:
            return
        c,w,_ = items[i]
        search(i+1,p | (1 << i),gain+w,r & ~c)
        search(i+1,p,gain,r)

    done = True
    try:
        search(0,0,0,full)
    except TimeoutError:
        done = False
    p,q = witness
    chosen = {m for j in bits(p) for m,_ in items[j][2]} | {O[i][0] for i in bits(q)}
    assert all(u & v for u in chosen for v in chosen)
    family = {x for x,m in masks.items() if m in chosen}
    assert len(family) == best and a in family
    maximal = [x for x in sorted(family) if all(x | (1 << j) not in family
                                                 for j in range(n) if not x >> j & 1)]
    print("filtered", "EXACT OPTIMUM" if done else "lower bound only", best,
          "nodes",nodes,"bipartite subproblems",complete.cache_info().misses,
          "maximal omissions by size",sorted(Counter(x.bit_count() for x in maximal).items()),
          flush=True)
    if done or best > 1024:
        down = set().union(*(set(subsets(x)) for x in maximal))
        assert all(hosts(x|y) for i,x in enumerate(maximal) for y in maximal[:i+1])
        print("downclosure",len(down),"number of generator pairs including self",
              len(maximal)*(len(maximal)+1)//2,flush=True)
        if best > 1024:
            print("COUNTEREXAMPLE n,D,maximal omission bitmasks",n,D,maximal)
        elif done:
            assert len(down) == best
            print("unfiltered anchor optimum",max(best,2**len(D)),
                  "(two-host exclusion and a full anchor host)")

solve(27, (0,1,4,7,9,10,12,18,21,22), (0,9,18))
```
