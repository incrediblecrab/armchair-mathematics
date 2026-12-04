```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter

def graph(n, edges):
    g = [0]*n
    for u,v in edges:
        g[u] |= 1<<v
        g[v] |= 1<<u
    return tuple(g)

def add(g,m):
    return tuple(r | (((m>>i)&1)<<len(g)) for i,r in enumerate(g)) + (m,)

seed = graph(6, [(0,1),(1,2),(0,3),(1,4),(2,5),(3,4),(4,5),(3,5)])

def sig(g,s):
    return sum(((g[u]>>v)&1)<<j for j,(u,v) in enumerate(combinations(s,2)))

bad4, bad3 = {}, {}
for p in permutations(range(5)):
    h = graph(5,zip(p,p[1:]))
    bad4.setdefault(sig(h,range(4)),set()).add(h[4]&15)
    if h[3] & 16:
        bad3.setdefault(sig(h,range(3)),{}).setdefault(h[3]&7,set()).add(h[4]&7)
assert sum(map(len,bad4.values())) == 60
assert sum(len(q) for d in bad3.values() for q in d.values()) == 24

@lru_cache(None)
def tables(n):
    return ((1<<(1<<n))-1,
            tuple(sum(1<<m for m in range(1<<n) if (m>>i)&1) for i in range(n)))

def cell(full,bits,s,p):
    t = full
    for j,u in enumerate(s):
        t &= bits[u] if (p>>j)&1 else ~bits[u]
    return t

@lru_cache(None)
def forbidden(n,s,code):
    full,bits = tables(n)
    return sum(cell(full,bits,s,p) for p in bad4[code])

@lru_cache(None)
def quadruples(n):
    return [(s,tuple(combinations(s,2))) for s in combinations(range(n),4)]

def allowed(g):
    n = len(g)
    _,b = tables(n)
    ok = b[0]|b[1]|b[2]
    for s,edges in quadruples(n):
        code = sum(((g[u]>>v)&1)<<j for j,(u,v) in enumerate(edges))
        if code in bad4:
            ok &= ~forbidden(n,s,code)
    return ok

def indices(t):
    while t:
        x = t & -t
        yield x.bit_length()-1
        t ^= x

def flip(t):
    if t >= 64:
        return 129-t
    return sum(((t>>i)&1)<<j for i,j in enumerate((2,1,0,5,4,3)))

def canon(w):
    return min(v[i:]+v[:i] for u in (w,tuple(map(flip,w)))
               for v in (u,u[::-1]) for i in range(len(w)))

colors = tuple(m for m in indices(allowed(seed)) if m&5 and not m&2)

def templates(h,o):
    used = (3,5)[:o]
    ubits = sum(1<<v for v in used)
    seen = set()
    def gen(g,vs,w):
        i = len(w)
        if i == h:
            key = canon(w)
            if key not in seen:
                seen.add(key)
                yield key,g,vs
            return
        ok = allowed(g)
        req = sum(1<<v for j,v in enumerate(vs) if (i-j)%h in (1,h-1))
        for t in colors:
            if not ((t^req)&ubits) and (ok>>(t|req))&1:
                yield from gen(add(g,t|req),vs+(len(g),),w+(t,))
    yield from gen(seed,used,(64,65)[:o])

def coordinates(n,masks):
    return [sum(1<<j for j,m in enumerate(masks) if (m>>u)&1) for u in range(n)]

def compatibility(g,masks,bits):
    # Each single mask is valid. Any remaining P5 must use both adjacent
    # representatives and exactly three named vertices.
    full = (1<<len(masks))-1
    rows = [full]*len(masks)
    for s in combinations(range(len(g)),3):
        patterns = bad3.get(sig(g,s))
        if not patterns:
            continue
        cells = {p:cell(full,bits,s,p) for p in patterns}
        for p,qs in patterns.items():
            drop = sum(cells[q] for q in qs)
            if drop:
                keep = ~drop
                for j in indices(cells[p]):
                    rows[j] &= keep
    assert all(r & (1<<j) for j,r in enumerate(rows))
    return rows

def safety(g,k,bits,rows):
    n = len(g)
    full = (1<<len(rows))-1
    walk = [tuple(indices(r|(1<<i))) for i,r in enumerate(g)]
    if k == 1:
        moves = walk
        D = [full & ~b for b in bits]
    else:
        pos = list(combinations_with_replacement(range(n),2))
        idx = {p:i for i,p in enumerate(pos)}
        moves = [tuple({idx[min(u,v),max(u,v)] for u in walk[a] for v in walk[b]})
                 for a,b in pos]
        D = [full & ~(bits[a]|bits[b]) for a,b in pos]
    cache = {0:0}
    history = []
    while True:
        history.append((sum(x.bit_count() for x in D),sum(map(bool,D))))
        for x in set(D)-cache.keys():
            y = 0
            for j in indices(x):
                y |= rows[j]
                if y == full:
                    break
            cache[x] = y
        pred = [cache[x] for x in D]
        E = D.copy()
        for i,targets in enumerate(moves):
            for q in targets:
                E[i] &= pred[q]
                if not E[i]:
                    break
        if E == D:
            return history
        D = E

def first_empty(hist,npos):
    return next((i for i,(_,count) in enumerate(hist) if count<npos),-1)

def contains_p5(g):
    # Independent induced-path DFS for every explicit named graph.
    def extend(v,used,blocked):
        if used.bit_count() == 5:
            return True
        return any(extend(u,used|(1<<u),blocked|g[v])
                   for u in indices(g[v] & ~(used|blocked)))
    return any(extend(v,1<<v,0) for v in range(len(g)))

sm = list(indices(allowed(seed)))
sb = coordinates(6,sm)
sr = compatibility(seed,sm,sb)
assert (sum(r.bit_count() for r in sr)-len(sr))//2 == 442
assert safety(seed,2,sb,sr) == [(139,21)]

expected = {(4,0):323,(4,1):60,(4,2):5,(5,0):506,(5,1):79,(5,2):3}
for h in (4,5):
    for o in (0,1,2):
        abstract, concrete, surviving = Counter(), Counter(), Counter()
        sample = None
        for key,g,vs in templates(h,o):
            assert not contains_p5(g)
            n = len(g)
            npairs = n*(n+1)//2
            masks = list(indices(allowed(g)))
            bits = coordinates(n,masks)
            rows = compatibility(g,masks,bits)
            hist = safety(g,2,bits,rows)
            r = first_empty(hist,npairs)
            abstract[r] += 1
            if r == -1:
                endpoint = any(all((g[e]>>v)&1 for v in vs) for e in (0,2))
                surviving["endpoint-complete" if endpoint else "neither"] += 1
                surviving["no pruning" if len(hist)==1 else "some pruning"] += 1
                if sample is None:
                    sample = (key,len(masks),hist)
            closed = [v|(1<<i) for i,v in enumerate(g)]
            cb = coordinates(n,closed)
            one = first_empty(safety(g,1,cb,closed),n)
            two = first_empty(safety(g,2,cb,closed),npairs)
            concrete[(one,two)] += 1
        assert sum(abstract.values()) == expected[h,o]
        print("hole/overlap",h,o,"abstract first empty (-1=survives)",dict(abstract),
              "survivor breakdown",dict(surviving),
              "actual (one,two) first empty",dict(concrete),
              "sample survivor (canonical word, mask count, rounds)",sample,flush=True)
```
