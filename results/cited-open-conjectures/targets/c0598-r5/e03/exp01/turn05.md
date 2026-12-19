```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
from pysat.solvers import Minisat22

def graph(n, edges):
    g = [0]*n
    for u,v in edges:
        g[u] |= 1<<v
        g[v] |= 1<<u
    return tuple(g)

def add(g,m):
    return tuple(r | (((m>>i)&1)<<len(g)) for i,r in enumerate(g)) + (m,)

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

def moves(g):
    walk = [tuple(indices(r|(1<<i))) for i,r in enumerate(g)]
    pos = list(combinations_with_replacement(range(len(g)),2))
    idx = {p:i for i,p in enumerate(pos)}
    return pos,idx,[{idx[min(u,v),max(u,v)] for u in walk[a] for v in walk[b]}
                    for a,b in pos]

def refuge(g):
    # A clique of mutually edge-compatible masks is jointly realizable:
    # an induced P5 cannot contain three vertices of a clique.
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
    pos,idx,step = moves(g)
    esc = [full & ~(bits[a]|bits[b]) for a,b in pos]
    anchors = [((0,2),4),((1,2),3),((0,1),5)]
    direct = {esc[q]&bits[r] for p,r in anchors for q in step[idx[p]]}
    clauses = [[-i-1,-j-1] for i,row in enumerate(rows)
               for j in indices(((1<<i)-1)&~row)]
    cover = set(esc)
    def clause(t):
        return [i+1 for i in indices(t)]
    def witness(s):
        v = set(s.get_model())
        return tuple(m for i,m in enumerate(masks,1) if i in v)
    with Minisat22(bootstrap_with=clauses+[clause(t) for t in cover]) as solver:
        if not solver.solve():
            return "no covering clique",()
        plain = witness(solver)
        gate = M+1
        for t in direct:
            solver.add_clause([-gate]+clause(t))
        if solver.solve(assumptions=[gate]):
            return "all anchors directly enter clique",witness(solver)
        solver.add_clause([-gate])

        # Allow actual named replies for any number of turns before entering
        # the refuge. This test is exact for extensions by a covering clique.
        closed = [r|(1<<v) for v,r in enumerate(g)]
        var = {(i,r):gate+1+i*n+r for i,(a,b) in enumerate(pos)
               for r in indices(((1<<n)-1)&~(closed[a]|closed[b]))}
        for p,r in anchors:
            solver.add_clause([var[idx[p],r]])
        for (i,r),v in var.items():
            for q in step[i]:
                named = [var[q,t] for t in indices(closed[r]) if (q,t) in var]
                solver.add_clause([-v]+named+clause(esc[q]&bits[r]))
        if solver.solve():
            return "all anchors survive with named replies",witness(solver)
        return "covers all openings but not all anchors",plain

def exact(g,nc,restricted=None):
    n = len(g)
    board = n if restricted is None else restricted
    base = tuple(r&((1<<board)-1) for r in g[:board])
    closed = [r|(1<<v) for v,r in enumerate(g)]
    if nc == 2:
        pos,idx,step = moves(base)
    else:
        pos = [(i,) for i in range(board)]
        idx = {p:i for i,p in enumerate(pos)}
        step = [list(indices(u|(1<<v))) for v,u in enumerate(base)]
    full = (1<<n)-1
    D = [full & ~closed[p[0]] & ~closed[p[-1]] for p in pos]
    hist = []
    while True:
        hist.append((sum(x.bit_count() for x in D),sum(map(bool,D))))
        pred = [sum(1<<r for r in range(n) if closed[r]&x) for x in D]
        E = D.copy()
        for i,qs in enumerate(step):
            for q in qs:
                E[i] &= pred[q]
        if E == D:
            return hist,D,idx
        D = E

def pathsets(g,k):
    found = set()
    def extend(v,used,blocked):
        if used.bit_count()==k:
            found.add(used)
        else:
            for u in indices(g[v]&~(used|blocked)):
                extend(u,used|(1<<u),blocked|g[v])
    for v in range(len(g)):
        extend(v,1<<v,0)
    return len(found)

for h,o in [(0,0)]+[(h,o) for h in (4,5) for o in (0,1,2)]:
    counts = Counter()
    best = None
    for w,g in ([((),seed)] if h==0 else templates(h,o)):
        tag,K = refuge(g)
        counts[tag] += 1
        if tag.startswith("all anchors") and (best is None or len(K)<len(best[2])):
            best = (w,g,K)
    print("hole/overlap",h,o,"covering-clique tests",dict(counts),flush=True)
    if best is not None:
        w,g,K = best
        n = len(g)
        f = g
        for m in K:
            f = add(f,m | (((1<<(len(f)-n))-1)<<n))
        p4,p5 = pathsets(f,4),pathsets(f,5)
        hist,D,idx = exact(f,2,n)
        anchors = [bool(D[idx[p]]&(1<<r)) for p,r in [((0,2),4),((1,2),3),((0,1),5)]]
        assert p4 and not p5 and all(D) and all(anchors)
        h1,_,_ = exact(f,1)
        h2,_,_ = exact(f,2)
        print("explicit extension: actual hole word",w,"clique masks",K,
              "P4/P5 vertex sets",(p4,p5),"named two-cop rounds",hist,
              "unrestricted one/two rounds",h1,h2,flush=True)
```
