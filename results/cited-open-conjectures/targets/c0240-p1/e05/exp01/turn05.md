```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
from random import Random
from time import monotonic
import networkx as nx

cases = [
    (8, (0,1,2,3,4,5,6), 21),
    (9, (0,1,2,3,4,5,6), 3),
    (9, (0,1,2,3,4,6,7), 6),
    (12, (0,1,3,4,6,7,9), 2),
    (16, (0,1,4,5,8,9,12), 2),
]

def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def rank(cols):
    piv = {}
    for x in cols:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

def basis_certificate(n,D):
    blocks = [tuple((x+t)%n for x in D) for t in range(n)]
    rng = Random(71000+n)
    for attempt in range(512):
        v = [0]*n
        for i,x in enumerate(D):
            v[x] = 1<<i
        order = [x for x in range(n) if not v[x]]
        rng.shuffle(order)
        for x in order:
            forbidden = set()
            for block in blocks:
                if x not in block:
                    continue
                span = {0}
                for y in block:
                    if v[y]:
                        span |= {z^v[y] for z in span}
                forbidden.update(span)
            allowed = sorted(set(range(1,128))-forbidden)
            if not allowed:
                break
            v[x] = rng.choice(allowed)
        else:
            assert all(rank(v[x] for x in block)==7 for block in blocks)
            return v
    return None

def exact_pool(n,masks,w):
    N = len(masks)
    conflict = [sum(1<<j for j,q in enumerate(masks) if not p&q) for p in masks]
    subsets = [sum(1<<j for j,q in enumerate(masks) if not q&~p) for p in masks]
    edges = sorted(((i,j) for i in range(N) for j in indices(conflict[i]) if j>i),
                   key=lambda e: (masks[e[0]]|masks[e[1]]).bit_count(), reverse=True)
    stats = Counter()
    @lru_cache(None)
    def weight(V):
        return sum(w[i] for i in indices(V))
    def greedy(V,order):
        chosen = 0
        for i in order:
            if V>>i&1:
                chosen |= 1<<i
                V &= ~conflict[i]
        return chosen
    @lru_cache(None)
    def solve(V):
        stats['nodes'] += 1
        if not V:
            return 0
        ids = list(indices(V))
        free = sum(1<<i for i in ids if not conflict[i]&V)
        if free:
            return free | solve(V^free)
        best = max((greedy(V, sorted(ids,key=f)) for f in (
            lambda i: (-masks[i].bit_count(),-w[i],i),
            lambda i: (-w[i],-masks[i].bit_count(),i),
            lambda i: (weight(conflict[i]&V),-w[i],i),
        )), key=weight)
        lo = weight(best)
        # Each matched unit of weight is a disjoint pair, at most one selectable.
        cap = [w[i] if V>>i&1 else 0 for i in range(N)]
        ub = weight(V)
        for i,j in edges:
            z = min(cap[i],cap[j])
            cap[i] -= z
            cap[j] -= z
            ub -= z
        assert lo<=ub
        if lo==ub:
            stats['pair_bounds'] += 1
            return best
        # Fractional vertex-cover bound using the integral bipartite double cover.
        s,t = 2*N,2*N+1
        G = nx.DiGraph()
        for i in ids:
            G.add_edge(s,i,capacity=w[i])
            G.add_edge(N+i,t,capacity=w[i])
            for j in indices(V&conflict[i]):
                G.add_edge(i,N+j,capacity=weight(V)+1)
        cut, (left,right) = nx.minimum_cut(G,s,t)
        ub = min(ub,weight(V)-(int(cut)+1)//2)
        assert lo<=ub
        if lo==ub:
            stats['flow_bounds'] += 1
            return best
        # A maximum family containing a subset of p must also contain p.
        i = max(ids,key=lambda i:(min(weight(conflict[i]&V),weight(subsets[i]&V)),
                                   weight(conflict[i]&V),w[i]))
        take = (1<<i) | solve(V & ~((1<<i)|conflict[i]))
        if weight(take)>lo:
            best,lo = take,weight(take)
        if lo<ub:
            omit = solve(V&~subsets[i])
            if weight(omit)>lo:
                best = omit
        return best
    chosen = solve((1<<N)-1)
    assert all(not conflict[i]&chosen for i in indices(chosen))
    return weight(chosen),[masks[i] for i in indices(chosen)],stats

tic = monotonic()
totals = Counter()
for n,D,expected in cases:
    full = (1<<n)-1
    def rot(p,t):
        t %= n
        return ((p<<t)&full)|(p>>(n-t))
    d = sum(1<<x for x in D)
    blocks = [rot(d,t) for t in range(n)]
    places = {}
    for t,b in enumerate(blocks):
        h = b
        while True:
            places[h] = places.get(h,0) | (1<<t)
            if not h:
                break
            h = (h-1)&b
    bymask = defaultdict(list)
    for h,p in places.items():
        bymask[p].append(h)
    v = basis_certificate(n,D)
    print("BASIS",n,D,"columns by residue",v,flush=True)
    anchors = sorted({min(rot(p,-s) for s in indices(p)) for h,p in places.items()
                      if h and p.bit_count()>=2})
    results = []
    for A in anchors:
        k = A.bit_count()
        w = {p:len(hs) for p,hs in bymask.items() if p&A and p.bit_count()>=k}
        while w:
            new = {p:wp for p,wp in w.items() if sum(z for q,z in w.items() if p&q)>=129}
            if len(new)==len(w):
                break
            w = new
        if not w:
            continue
        masks = sorted(w)
        opt,chosen,stats = exact_pool(n,masks,[w[p] for p in masks])
        holes = [h for p in chosen for h in bymask[p]]
        assert len(set(holes))==len(holes)==opt
        assert all(places[h]&places[g] for h,g in combinations_with_replacement(holes,2))
        if v:
            colors = []
            for h in holes:
                c = 0
                for x in indices(h):
                    c ^= v[x]
                colors.append(c)
            assert len(set(colors))==opt
        if opt>=129:
            witness = holes[:129]
            assert all(any(not (h|g)&~b for b in blocks)
                       for h,g in combinations_with_replacement(witness,2))
            print("COUNTEREXAMPLE n,D,129 hole bitmasks:",n,D,witness,flush=True)
            raise SystemExit
        results.append((A,opt))
        totals.update(stats)
    assert len(results)==expected
    print("EXACT degree-pruned pool optima (anchor bitmask,optimum)",results,flush=True)
print("TOTAL",sum(c for _,_,c in cases),"pools;",dict(totals),
      "seconds",round(monotonic()-tic,2),flush=True)
```
