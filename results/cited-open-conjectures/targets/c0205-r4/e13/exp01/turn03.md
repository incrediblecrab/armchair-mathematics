```python
from collections import Counter
from functools import cache
from itertools import combinations

# Independent check of the raw mark-cover count: no SAT solver, NetworkX,
# fragment disjointness, or assumption that the assembled digraph is strong.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def subsets_of_size(mask, k):
    return [sum(1 << i for i in s) for s in combinations(bits(mask), k)]

# Generate rooted tree shapes by multisets of branches; canonicalize over
# all possible roots after coloring. The size sieve bounds m by 11-2=9.
shapes = {1: [()]}
for m in range(2, 10):
    pool = [(s, t) for s in range(1, m) for t in shapes[s]]
    def branches(rem, start):
        if not rem:
            yield ()
        else:
            for j in range(start, len(pool)):
                s, t = pool[j]
                if s > rem:
                    break
                for rest in branches(rem-s, j):
                    yield (t,) + rest
    shapes[m] = list(branches(m-1, 0))

trees = {}
for m, ts in shapes.items():
    for t in ts:
        adj, colors = [], []
        def unfold(t, parent, color):
            v = len(adj)
            adj.append([])
            colors.append(color)
            if parent >= 0:
                adj[v].append(parent)
                adj[parent].append(v)
            for child in t:
                unfold(child, v, color ^ 1)
        unfold(t, -1, 0)
        if m + sum(len(ns) == 1 for ns in adj) > 11:
            continue
        for flip in range(2):
            qv = [v for v in range(m) if colors[v] == flip]
            pv = [v for v in range(m) if colors[v] != flip]
            if max(len(qv), len(pv)) > 5:
                continue
            def code(v, par):
                return (colors[v] ^ flip,
                        tuple(sorted(code(w,v) for w in adj[v] if w != par)))
            key = min(code(v,-1) for v in range(m))
            edges = tuple((i,pv.index(w)) for i,v in enumerate(qv) for w in adj[v])
            trees.setdefault(key,(len(qv),len(pv),edges))
catalog = [trees[k] for k in sorted(trees)]

def forests(q,p,c,start=0):
    if not c:
        if q == p == 0:
            yield ()
        return
    if max(p,q) > 5*c or p+q < c:
        return
    for j in range(start,len(catalog)):
        a,b,es = catalog[j]
        if a <= q and b <= p:
            for rest in forests(q-a,p-b,c-1,j):
                yield ((a,b,es),) + rest

@cache
def restrictions(m,T,b):
    # A pure mark shore T with exactly b internal external neighbors
    # has some B of size b outside T. Relax equality to containment in B.
    outside = ((1<<m)-1) ^ T
    scatter = sum(1<<(m*i) for i in bits(T))
    return [(outside^B)*scatter for B in subsets_of_size(outside,b)]

def geometry(m,n,H):
    ds = [0]*m
    incoming = [0]*n
    eid = {}
    for e,(i,j) in enumerate(H):
        ds[i] += 1
        incoming[j] |= 1<<i
        eid[i,j] = e
    needs = tuple(max(0,4-d) for d in ds)
    dom = [set() for _ in H]
    for T in range(1,1<<m):
        hit = [(j,s&T) for j,s in enumerate(incoming) if s&T]
        b = 3-len(hit)
        t = T.bit_count()
        if not 0 <= b <= m-t:
            continue
        rows = [needs[i] for i in bits(T)]
        if max(rows) > t-1+b or sum(rows) > t*min(3,t-1)+b*min(3,t):
            continue
        for j,s in hit:
            if s & (s-1) == 0:
                dom[eid[s.bit_length()-1,j]].update(restrictions(m,T,b))
    return needs,dom

@cache
def port_limits(m):
    full = (1<<m)-1
    triples = subsets_of_size(full,3)
    return [[sum(1<<j for j,t in enumerate(triples) if (s&t).bit_count() <= k)
             for k in range(4)] for s in range(full+1)]

def degree_oracle(m,needs):
    full = (1<<m)-1
    ports = port_limits(m)
    sums = [sum(needs[i] for i in bits(T)) for T in range(full+1)]
    @cache
    def feasible(forbid):
        rows = [full & ~(1<<i) & ~(forbid>>(m*i)) for i in range(m)]
        if any(r.bit_count() < n for r,n in zip(rows,needs)):
            return False
        a = b = c = 0
        for r in rows:
            a,b,c = a|r, b|(a&r), c|(b&r)
        if b != full:
            return False
        must = full^c  # only two available entries: mandatory port
        k = 3-must.bit_count()
        if k < 0:
            return False
        possible = ports[full^must][k]
        # Fixed ports give column capacities 2/3. Row minima fit iff
        # for every U their sum is <= sum_j min(cap[j], deg_U(j)).
        # This is the row-to-column flow min-cut condition. After routing
        # the minima each column can independently be filled to capacity.
        levels = [(0,0,0)]*(full+1)
        for U in range(1,full+1):
            bit = U & -U
            r = rows[bit.bit_length()-1]
            a,b,c = levels[U^bit]
            a,b,c = a|r, b|(a&r), c|(b&r)
            levels[U] = a,b,c
            slack = a.bit_count()+b.bit_count()+c.bit_count()-sums[U]
            if slack < 0:
                return False
            if slack < 3:
                # A port costs one unit exactly on columns of U-degree >=3.
                possible &= ports[c][slack]
                if not possible:
                    return False
        return bool(possible)
    return feasible

def minimal_masks(masks):
    out = []
    for f in sorted(masks,key=int.bit_count):
        if not any((g&f) == g for g in out):
            out.append(f)
    return out

def check(q,p,H):
    qn,qd = geometry(q,p,H)
    pn,pd = geometry(p,q,tuple((j,i) for i,j in H))
    if any(not (a or b) for a,b in zip(qd,pd)):
        return "missing_geometry",0
    fits = [degree_oracle(q,qn),degree_oracle(p,pn)]
    domains = []
    for a,b in zip(qd,pd):
        opts = [(s,f) for s,fs in enumerate((a,b)) for f in minimal_masks(fs)
                if fits[s](f)]
        if not opts:
            return "missing_individual_Hall",0
        domains.append(opts)
    domains.sort(key=len)
    @cache
    def join(x,y):
        current = x,y
        for opts in domains:
            if any(f & ~current[s] == 0 for s,f in opts):
                continue
            for s,f in opts:
                acc = current[s] | f
                if fits[s](acc) and (join(x,acc) if s else join(acc,y)):
                    return True
            return False
        return True
    ok = join(0,0)
    return ("relaxed_cover" if ok else "joint_Hall_obstruction"),join.cache_info().currsize

for p,q,h,expected in [(6,9,13,25),(6,9,12,227),(7,8,13,52),
                       (7,8,12,354),(7,8,11,533)]:
    counts = Counter()
    states = maxstates = 0
    for parts in forests(q,p,15-h):
        a = b = 0
        H = []
        for i,j,edges in parts:
            H.extend((a+u,b+v) for u,v in edges)
            a += i
            b += j
        assert (a,b,len(H)) == (q,p,h)
        outcome,steps = check(q,p,H)
        counts[outcome] += 1
        states += steps
        maxstates = max(maxstates,steps)
    assert sum(counts.values()) == expected
    print((p,q,3,h),dict(counts),"joint states",states,"max/forest",maxstates,flush=True)
```
