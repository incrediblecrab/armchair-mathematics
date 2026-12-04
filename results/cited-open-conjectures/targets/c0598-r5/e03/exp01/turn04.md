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
    return tuple(row | (((m>>i)&1)<<len(g)) for i,row in enumerate(g)) + (m,)

def indices(t):
    while t:
        b = t & -t
        yield b.bit_length()-1
        t ^= b

def sig(g,s):
    return sum(((g[u]>>v)&1)<<j for j,(u,v) in enumerate(combinations(s,2)))

seed = graph(6, [(0,1),(1,2),(0,3),(1,4),(2,5),(3,4),(4,5),(3,5)])
bad4,bad3 = {},{}
for p in permutations(range(5)):
    h = graph(5,zip(p,p[1:]))
    bad4.setdefault(sig(h,range(4)),set()).add(h[4]&15)
    if h[3]&16:
        bad3.setdefault(sig(h,range(3)),{}).setdefault(h[3]&7,set()).add(h[4]&7)

def cell(full,bits,s,p):
    t = full
    for j,u in enumerate(s):
        t &= bits[u] if (p>>j)&1 else ~bits[u]
    return t

@lru_cache(None)
def tables(n):
    return (1<<(1<<n))-1, tuple(sum(1<<m for m in range(1<<n) if (m>>v)&1)
                                  for v in range(n))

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
                yield w,g
            return
        ok = allowed(g)
        req = sum(1<<v for j,v in enumerate(vs) if (i-j)%h in (1,h-1))
        for t in colors:
            if not ((t^req)&ubits) and (ok>>(t|req))&1:
                yield from gen(add(g,t|req),vs+(len(g),),w+(t,))
    yield from gen(seed,used,(64,65)[:o])

def model(g):
    n = len(g)
    masks = tuple(indices(allowed(g)))
    M = len(masks)
    full = (1<<M)-1
    bits = [sum(1<<j for j,m in enumerate(masks) if (m>>v)&1) for v in range(n)]
    rows = [full]*M
    for s in combinations(range(n),3):
        patterns = bad3.get(sig(g,s))
        if patterns:
            cells = {p:cell(full,bits,s,p) for p in patterns}
            for p,qs in patterns.items():
                drop = sum(cells[q] for q in qs)
                if drop:
                    for j in indices(cells[p]):
                        rows[j] &= ~drop

    # Keep every outside mask, including possible true twins, but track actual
    # named vertices separately. From actual y a move to an outside mask m
    # now requires y in m, not merely compatibility with a true twin of y.
    closed = [r|(1<<i) for i,r in enumerate(g)]
    seen = [b | (c<<M) for b,c in zip(bits,closed)]
    rows = [r | (m<<M) for r,m in zip(rows,masks)] + seen
    assert all(r & (1<<i) for i,r in enumerate(rows))
    return M,seen,rows

def fixed(g):
    n = len(g)
    M,seen,rows = model(g)
    full = (1<<len(rows))-1
    walk = [tuple(indices(r|(1<<i))) for i,r in enumerate(g)]
    pos = list(combinations_with_replacement(range(n),2))
    idx = {p:i for i,p in enumerate(pos)}
    moves = [tuple({idx[min(u,v),max(u,v)] for u in walk[a] for v in walk[b]})
             for a,b in pos]
    D = [full & ~(seen[a]|seen[b]) for a,b in pos]
    anchors = [((0,2),4), ((1,2),3), ((0,1),5)]
    def present(pair,v):
        return bool(D[idx[pair]] & (1<<(M+v)))
    cache = {0:0}
    history = []
    removed = [None]*3
    while True:
        for i,(pair,v) in enumerate(anchors):
            if removed[i] is None and not present(pair,v):
                removed[i] = len(history)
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
            break
        D = E
    return M, min(D)==0, tuple(removed), history

for h,o in [(0,0)]+[(h,o) for h in (4,5) for o in (0,1,2)]:
    counts,rounds = Counter(),Counter()
    sample = None
    for w,g in ([((),seed)] if h==0 else templates(h,o)):
        M,global_win,removed,history = fixed(g)
        tag = ("empty opening" if global_win else
               "actual y excluded" if removed[0] is not None else
               "required x or z excluded" if any(r is not None for r in removed[1:]) else
               "all three anchors survive")
        counts[tag] += 1
        if any(r is not None for r in removed):
            rounds[min(r for r in removed if r is not None)] += 1
        elif sample is None:
            sample = (w,M,history)
    print("hole/overlap",h,o,"outcomes",dict(counts),
          "earliest anchor loss by round",dict(sorted(rounds.items())),
          "first anchored survivor (actual word, outside masks, rounds)",sample,flush=True)
```
