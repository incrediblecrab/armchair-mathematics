```python
import itertools as it
import random
from collections import Counter
import numpy as np

rng = random.Random(190632)
A = {9, 18, 36, 21, 42}

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def append(g, m):
    j = len(g)
    return tuple(a | (((m >> i) & 1) << j) for i, a in enumerate(g)) + (m,)

cycle = tuple((1 << ((i-1) % 6)) | (1 << ((i+1) % 6)) for i in range(6))

def paths6(g, first_only=False):
    def extend(u, allowed, left):
        opts = g[u] & allowed
        if left == 1:
            return opts.bit_count()
        total = 0
        for w in bits(opts):
            total += extend(w, allowed & ~g[u] & ~(1 << w), left-1)
            if first_only and total:
                break
        return total
    total = 0
    for v in range(len(g)):
        total += extend(v, ((1 << len(g))-1) ^ (1 << v), 5)
        if first_only and total:
            return True
    assert total % 2 == 0
    return total // 2

def comp(g, start, allowed):
    seen = 1 << start
    front = seen
    while front:
        nb = 0
        for u in bits(front):
            nb |= g[u]
        front = nb & allowed & ~seen
        seen |= front
    return seen

def profile(g):
    allv = (1 << len(g))-1
    H = comp(g, 5, allv & ~(g[2] | 4))
    mx, my = H & g[1], H & g[3]
    X, Y = mx & ~my, my & ~mx
    zero = sum(1 << i for i in range(6, len(g)) if not g[i] & 63)
    masks = {s & 63 for s in g[6:] if s & zero and s & 63}
    return H, X, Y, masks

def rooted_cycles(g):
    def rec(p):
        if len(p) == 6:
            if g[p[-1]] >> p[0] & 1:
                yield p
            return
        for u in bits(g[p[-1]]):
            if u in p:
                continue
            earlier = p[:-1] if len(p) < 5 else p[1:-1]
            if not any((g[u] >> v) & 1 for v in earlier):
                yield from rec(p+(u,))
    for u in range(len(g)):
        yield from rec((u,))

def relabel(g, order):
    return tuple(sum(1 << j for j,v in enumerate(order) if g[u] >> v & 1)
                 for u in order)

# Quotients with a common zero-mask witness for three distinct gateway
# types, plus independently rooted benchmark quotients with no such restriction.
templates = set()
z = append(cycle, 0)
g0 = append(z, 42 | 64)
for a in range(1, 64):
    if a == 42:
        continue
    for e in range(2):
        g1 = append(g0, a | 64 | (e << 7))
        if paths6(g1, True):
            continue
        for b in range(a+1, 64):
            if b == 42 or {a,b} <= A:
                continue
            for f in range(4):
                g = append(g1, b | 64 | (f << 7))
                if not paths6(g, True):
                    templates.add(g)
print("P6-free three-gateway common-witness quotients:", len(templates))

extra = set()
sample = sorted(templates)
rng.shuffle(sample)
for g in sample[:160]:
    for mask in rng.sample([34, 40], 2):
        choices = list(range(1 << (len(g)-6)))
        rng.shuffle(choices)
        for t in choices:
            q = append(g, mask | (t << 6))
            if not paths6(q, True):
                g = q
                extra.add(g)
                break

bench = set()
for seq in [(34,82,100,73,896,1261,3154,1124,1097),
            (42,82,100,73,896,1590,1307,1197,9298,5220,3145),
            (42,64,244,498,1001,2028,1638,5733,15706,32729,64854,131029,228173,442323,1014603)]:
    g = cycle
    for m in seq:
        g = append(g, m)
    assert not paths6(g, True)
    for p in rooted_cycles(g):
        rest = sorted(set(range(len(g))) - set(p))
        q = relabel(g, list(p)+rest)
        H,X,Y,m = profile(q)
        if len(m) >= 3 and m & A and m-A and X.bit_count() <= 5 and Y.bit_count() <= 3:
            bench.add(q)
print("additional quotients with escape masks / rooted benchmarks:", len(extra), len(bench))

def exact_W(g):
    n = len(g)
    closed = np.array([s | (1 << i) for i,s in enumerate(g)], dtype=np.uint32)
    nb = [list(bits(int(s))) for s in closed]
    safe = np.uint32((1 << n)-1) ^ (closed[:,None,None] | closed[None,:,None] | closed[None,None,:])
    tables = []
    for base in range(0,n,8):
        t = np.zeros(256, dtype=np.uint32)
        for i in range(1,256):
            j = (i & -i).bit_length()-1 + base
            t[i] = t[i & (i-1)] | (closed[j] if j<n else np.uint32(0))
        tables.append(t)
    W = safe
    root = []
    while True:
        root.append(int(W[1,2,3]))
        S = np.zeros_like(W)
        for j,t in enumerate(tables):
            S |= t[(W >> (8*j)) & 255]
        # Universal intersection over the three separately moving cops.
        for _ in range(3):
            S = np.stack([np.bitwise_and.reduce(S[:,:,v], axis=2) for v in nb])
        new = W & S
        if np.array_equal(new, W):
            break
        W = new
    return root, sum(bool(W[c]) for c in it.combinations_with_replacement(range(n),3))

def lift(g, w):
    owner = list(range(len(g))) + [i for i,k in enumerate(w) for _ in range(k-1)]
    blocks = [0]*len(g)
    for j,u in enumerate(owner):
        blocks[u] |= 1 << j
    B = [sum(blocks[v] for v in bits(s)) for s in g]
    return tuple(B[i] for i in owner)

groups = []
for family in (templates,extra,bench):
    entries = []
    for g in sorted(family):
        H,X,Y,m = profile(g)
        neutral = ((1 << len(g))-1) & ~(X|Y)
        entries.append((g,list(bits(H)),list(bits(X)),list(bits(Y)),
                        list(bits(neutral)),list(bits(neutral & H)),
                        [list(bits(s)) for s in g],list(bits(g[2]))))
    groups.append(entries)

best = None
for n in range(19,27):
    for sx,sy in ((5,2),(4,3)):
        pools = [[e for e in group if len(e[2]) <= sx and len(e[3]) <= sy
                  and len(e[0])+sx+sy-len(e[2])-len(e[3]) <= n] for group in groups]
        pools = [p for p in pools if p]
        counts, fixed = Counter(), Counter()
        seen = set()
        for attempt in range(18000):
            if not pools or len(seen) >= 32:
                break
            g,h,x,y,neutral,hn,nb,gate = rng.choice(rng.choice(pools))
            w = [1]*len(g)
            for verts,k in ((x,sx-len(x)),(y,sy-len(y))):
                for _ in range(k):
                    w[rng.choice(verts)] += 1
            for _ in range(n-sum(w)):
                w[rng.choice(hn if rng.random()<0.72 else neutral)] += 1
            if sum(w[i] for i in h)<12 or any(sum(w[i] for i in s)>n-13 for s in nb):
                continue
            hs = set(h)
            size = lambda j: sum(w[i] for i in nb[j] if i in hs)
            if any(size(j)>size(1) for j in gate):
                continue
            key = (g,tuple(w))
            if key in seen:
                continue
            seen.add(key)
            G = lift(g,w)
            H,X,Y,m = profile(G)
            assert H.bit_count() >= 12 and (X.bit_count(),Y.bit_count()) == (sx,sy)
            assert len(m)>=3 and m&A and m-A
            assert comp(G,5,(1<<n)-1).bit_count()==n
            assert max(s.bit_count() for s in G)<=n-13
            assert max((G[j]&H).bit_count() for j in bits(G[2]))==(G[1]&H).bit_count()
            # P6 is prime, but also check the actual expanded graph directly.
            assert not paths6(G,True)
            rows, st = exact_W(G)
            depth = next((i-1 for i,r in enumerate(rows) if not r&32), 999)
            counts[depth] += 1
            fixed[st] += 1
            score = (min(depth,3),-n,depth)
            if best is None or score > best[0]:
                best = (score,n,(sx,sy),[a & ((1<<i)-1) for i,a in enumerate(G)],
                        sorted(m),H.bit_count(),rows,st)
        print("n/split",n,(sx,sy),"last surviving round:counts",dict(counts),
              "stable nonempty multiset rows:counts",dict(fixed),flush=True)
print("best (score,n,split,earlier-neighbor masks,gateway types,|H|,root rows from W0,stable rows)",best)
```
