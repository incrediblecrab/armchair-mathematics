```python
from collections import defaultdict, Counter
from functools import lru_cache
from heapq import heappush, heappop
from itertools import product, count
from time import monotonic

# Conservative forward DP: remember saturation permanently; for an unsaturated
# vertex retain only the colors of its two CURRENT boundary neighbors.
# Unlike requiring prefix validity, this permits outstanding obligations.
def canon(c):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in c)

W = (4,5,6)
rows = {w: sorted({canon(c) for c in product(range(4), repeat=w)}) for w in W}
idx = {w: {c:i for i,c in enumerate(rows[w])} for w in W}
def bits(m):
    while m:
        x = m & -m
        yield x.bit_length()-1
        m -= x

def moves(w):
    return [(s,k) for k in range(2,w+1) if w+3-k in W for s in range(w)]

@lru_cache(None)
def meta(w,i,s,k):
    r = rows[w][i]
    p = tuple((s+j)%w for j in range(w))
    mid = sum(1<<j for j in p[1:k-1])
    v = w+3-k
    kept = (p[k-1], *p[k:], p[0])
    remap = tuple(sum(2<<t for t,j in enumerate(kept) if m>>j & 1)
                  for m in range(1<<w))
    a = tuple(r[j] for j in p[:k])
    newok = int(len(set(a)) >= 3)
    opts = []
    for c in range(4):
        upgrade = sum(1<<j for j in p[:k]
                      if len({r[(j-1)%w],r[(j+1)%w],c}) >= 3)
        dest = idx[v][canon((c, *(r[j] for j in kept)))]
        opts.append((mid & ~upgrade, remap[upgrade] | newok, dest))
    return remap,opts

def ears_next(w,e,s,k):
    return int(k==2) | sum(4<<t for t,j in enumerate(range(k,w))
                           if e>>((s+j)%w)&1)

@lru_cache(None)
def sub(m):
    return sum(1<<j for j in range(m+1) if j&m == j)

# A table is reduced only by dominance WITHIN one word. If (r,m) is
# present, any subset of its guaranteed-saturation bits is also a witness.
def advance(w,t,s,k):
    v = w+3-k
    out = {}
    for i,mm in t:
        remap,opts = meta(w,i,s,k)
        for m in mm:
            for need,extra,j in opts:
                if need & ~m:
                    continue
                n = remap[m] | extra
                stack = out.setdefault(j,[])
                if any(n & ~a == 0 for a in stack):
                    continue
                stack[:] = [a for a in stack if a & ~n]
                stack.append(n)
    return tuple(sorted((i,tuple(sorted(ms))) for i,ms in out.items()))

@lru_cache(None)
def need_final(w,e,i):
    r = rows[w][i]
    return sum(1<<j for j in range(w)
               if not(e>>j&1 and r[j-1] != r[(j+1)%w]))

def terminal(w,e,t):
    return any(need_final(w,e,i) & ~m == 0 for i,ms in t for m in ms)

sym = {}
for w in W:
    for s in range(w):
        for d in (1,-1):
            p = [(s+j*d)%w for j in range(w)]
            masks = [sum(1<<j for j in range(w) if m>>p[j]&1) for m in range(1<<w)]
            inds = [idx[w][canon(r[j] for j in p)] for r in rows[w]]
            sym[w,s,d] = masks,inds

def encode(w,e,t):
    imgs = []
    em = min(sym[w,s,d][0][e] for s in range(w) for d in (1,-1))
    for s in range(w):
        for d in (1,-1):
            masks,inds = sym[w,s,d]
            if masks[e] != em:
                continue
            b = 0
            for i,ms in t:
                z = 0
                for m in ms:
                    z |= sub(masks[m])
                b |= z << (inds[i]<<w)
            imgs.append(b)
    return em, sorted(set(imgs))

def init():
    return tuple(sorted((idx[4][r],(15,)) for r in
                        ((0,1,0,1),(0,1,0,2),(0,1,2,1))))

def solve():
    hard = defaultdict(dict)
    heap = []
    serial = count()
    stats = Counter()
    start = monotonic()
    def insert(w,e,t,path):
        em,orb = encode(w,e,t)
        key = orb[0]
        bucket = hard[w,em]
        if key in bucket:
            return
        size = key.bit_count()
        for a,sz in bucket.items():
            if sz < size and any(a & y == a for y in orb):
                return
        old = [a for a,sz in bucket.items()
               if sz > size and any(a & y == y for y in orb)]
        for a in old:
            del bucket[a]
        bucket[key] = size
        # Compare densities across widths, and use depth to avoid any single
        # long branch monopolizing the work.
        score = 20*size/(len(rows[w])*(1<<w)) + 0.12*len(path)
        heappush(heap,(score,next(serial),w,e,em,key,t,path))
    insert(4,0,init(),())
    while heap:
        _,_,w,e,em,key,t,path = heappop(heap)
        if key not in hard[w,em]:
            continue
        stats['expanded'] += 1
        for s,k in moves(w):
            v,ne = w+3-k,ears_next(w,e,s,k)
            u = advance(w,t,s,k)
            stats['edges'] += 1
            if not terminal(v,ne,u):
                print("Conservative rejection (requires exact recheck)",path+((s,k),),
                      "width",v,"ear mask",ne,"color patterns",len(u),
                      "maximal rows",sum(len(ms) for _,ms in u),dict(stats),flush=True)
                return path+((s,k),)
            insert(v,ne,u,path+((s,k),))
        if stats['expanded']%1000 == 0:
            print(dict(stats),"antichain",sum(map(len,hard.values())),
                  "depth",len(path),"elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start > 245:
            print("Budget reached",dict(stats),"antichain",sum(map(len,hard.values())),
                  "depth",len(path),flush=True)
            return
    print("Inductive closure",dict(stats),"antichain",
          {k:len(v) for k,v in sorted(hard.items())},flush=True)
    # Verify all moves out of the remaining canonical tables, not only those
    # visited while the antichain was changing.
    checked = 0
    for (w,e),bucket in list(hard.items()):
        for b in bucket:
            t = []
            for i in range(len(rows[w])):
                z = (b >> (i<<w)) & ((1<<(1<<w))-1)
                if z:
                    ms = [m for m in bits(z) if not any(z>>(m|1<<j)&1
                          for j in range(w) if not m>>j&1)]
                    t.append((i,ms))
            assert terminal(w,e,t)
            for s,k in moves(w):
                v = w+3-k
                u = advance(w,t,s,k)
                em,orb = encode(v,ears_next(w,e,s,k),u)
                assert any(a&y==a for y in orb for a in hard[v,em])
                checked += 1
    print("Verified closure transitions",checked,flush=True)

word = solve()
if word:
    # Independent unrestricted certificate on the actual graph, with one-hot
    # vertex colors. For each color set of size threshold-1, require a
    # neighbor whose color is outside it. No edge-properness clauses.
    from itertools import combinations
    from pysat.solvers import Solver
    G = [set() for _ in range(9)]
    def edge(u,v):
        G[u].add(v)
        G[v].add(u)
    for g,(p,x) in enumerate(product((0,2),(1,3)),5):
        for u,v in combinations((p,x,4,g),2):
            edge(u,v)
    bd = list(range(4))
    for s,k in word:
        p = bd[s:] + bd[:s]
        y = len(G)
        G.append(set())
        for j in p[:k]:
            edge(y,j)
        bd = [y,p[k-1],*p[k:],p[0]]
    def x(v,c):
        return 1+4*v+c
    with Solver(name='g3') as sol:
        for j,adj in enumerate(G):
            sol.add_clause([x(j,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sol.add_clause([-x(j,a),-x(j,b)])
            for S in combinations(range(4),min(len(adj),3)-1):
                sol.add_clause([x(i,c) for i in adj for c in range(4) if c not in S])
        ok = sol.solve()
        print("Unrestricted SAT:",ok,"vertices",len(G),"edges",sum(map(len,G))//2)
        if ok:
            m = set(sol.get_model())
            c = [next(a for a in range(4) if x(j,a) in m) for j in range(len(G))]
            counts = [len({c[i] for i in adj}) for adj in G]
            assert all(z>=min(3,len(adj)) for z,adj in zip(counts,G))
            print("Witness",c,"open-neighbor counts",counts)
```
