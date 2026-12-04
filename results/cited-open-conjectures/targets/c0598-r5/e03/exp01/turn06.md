```python
from itertools import combinations, permutations
from functools import lru_cache, reduce
from operator import and_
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

def ix(t):
    while t:
        b = t & -t
        yield b.bit_length()-1
        t ^= b

def sig(g,s):
    return sum(((g[u]>>v)&1)<<i for i,(u,v) in enumerate(combinations(s,2)))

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
def quads(n):
    return [(s,tuple(combinations(s,2))) for s in combinations(range(n),4)]

@lru_cache(maxsize=10000)
def allowed(g):
    n = len(g)
    _,b = tables(n)
    ok = b[0]|b[1]|b[2]
    for s,edges in quads(n):
        code = sum(((g[u]>>v)&1)<<i for i,(u,v) in enumerate(edges))
        if code in bad4:
            ok &= ~forbidden(n,s,code)
    return ok

def flip(t):
    return 129-t if t>=64 else sum(((t>>i)&1)<<j for i,j in enumerate((2,1,0,5,4,3)))

def canon(w):
    return min(v[i:]+v[:i] for u in (w,tuple(map(flip,w)))
               for v in (u,u[::-1]) for i in range(len(w)))

colors = tuple(m for m in ix(allowed(seed)) if m&5 and not m&2)

def templates(h,o):
    used = (3,5)[:o]
    ubits = sum(1<<v for v in used)
    seen = set()
    def gen(g,vs,w):
        i = len(w)
        if i==h:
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

anchors = [(0,2,4),(1,2,3),(0,1,5)]

def completion(g):
    n = len(g)
    masks = tuple(ix(allowed(g)))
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
                    for j in ix(cells[p]):
                        rows[j] &= ~drop
    pos = [(a,b) for a in range(n) for b in range(a,n)]
    idx = {p:i for i,p in enumerate(pos)}
    closed = [r|(1<<i) for i,r in enumerate(g)]
    walk = [tuple(ix(r)) for r in closed]
    step = [{idx[min(u,v),max(u,v)] for u in walk[a] for v in walk[b]} for a,b in pos]
    esc = [full & ~(bits[a]|bits[b]) for a,b in pos]
    def clause(t):
        return [i+1 for i in ix(t)]
    clauses = [[-i-1,-j-1] for i,row in enumerate(rows)
               for j in ix(((1<<i)-1)&~row)]
    var = {(i,r):M+1+i*n+r for i,(a,b) in enumerate(pos)
           for r in ix(((1<<n)-1)&~(closed[a]|closed[b]))}
    with Minisat22(bootstrap_with=clauses+[clause(t) for t in set(esc)]) as sol:
        if not sol.solve():
            return None
        for a,b,r in anchors:
            sol.add_clause([var[idx[a,b],r]])
        for (i,r),v in var.items():
            for q in step[i]:
                named = [var[q,t] for t in walk[r] if (q,t) in var]
                sol.add_clause([-v]+named+clause(esc[q]&bits[r]))
        if not sol.solve():
            return None
        # Shrink this witness by inclusion, without assuming minimum cardinality.
        selected = {i for i in sol.get_model() if 1<=i<=M}
        for i in set(range(1,M+1))-selected:
            sol.add_clause([-i])
        for i in sorted(selected,reverse=True):
            if sol.solve(assumptions=[-i]):
                sol.add_clause([-i])
                selected.remove(i)
        return tuple(masks[i-1] for i in sorted(selected))

def induced_paths(g,k,first=False):
    found = set()
    def dfs(v,used,blocked,d):
        if d==k:
            found.add(used)
            return first
        for u in ix(g[v]&~(used|blocked)):
            if dfs(u,used|(1<<u),blocked|g[v],d+1):
                return True
        return False
    for v in range(len(g)):
        if dfs(v,1<<v,0,1):
            break
    return len(found)

def exact(g,k,board):
    n = len(g)
    closed = [r|(1<<i) for i,r in enumerate(g)]
    walk = [tuple(ix(c&((1<<board)-1))) for c in closed[:board]]
    full = (1<<n)-1
    safe = [full&~c for c in closed[:board]]
    cache = {0:0}
    def pred(x):
        if x not in cache:
            y = 0
            for r in ix(x):
                y |= closed[r]
            cache[x] = y
        return cache[x]
    if k==1:
        D = safe
        hist = []
        while True:
            hist.append((sum(x.bit_count() for x in D),sum(map(bool,D))))
            R = [pred(x) for x in D]
            E = [x & reduce(and_,(R[u] for u in walk[a])) for a,x in enumerate(D)]
            if E==D:
                return hist,D
            D = E
    D = [[x&y for y in safe] for x in safe]
    hist = []
    while True:
        states = [D[a][b] for a in range(board) for b in range(a,board)]
        hist.append((sum(x.bit_count() for x in states),sum(map(bool,states))))
        if not any(states):
            return hist,D
        R = [[pred(x) for x in row] for row in D]
        T = [[reduce(and_,(row[v] for v in w)) for w in walk] for row in R]
        cols = list(zip(*T))
        E = [[x & reduce(and_,(col[u] for u in walk[a]))
              for x,col in zip(row,cols)] for a,row in enumerate(D)]
        if E==D:
            return hist,D
        D = E

expected = {(4,0):319,(4,1):60,(4,2):5,(5,0):428,(5,1):71,(5,2):3}
best = None
for (h,o),want in expected.items():
    copnum,rounds,orders = Counter(),Counter(),Counter()
    for w,g in templates(h,o):
        K = completion(g)
        if K is None:
            continue
        n = len(g)
        f = g
        for m in K:
            f = add(f,m | (((1<<(len(f)-n))-1)<<n))
        N = len(f)
        assert not induced_paths(f,5,first=True)
        hr,dr = exact(f,2,n)
        assert all(all(row) for row in dr)
        assert all(dr[a][b]&(1<<r) for a,b,r in anchors)
        h1,d1 = exact(f,1,N)
        h2,d2 = exact(f,2,N)
        assert not any(any(row) for row in d2)
        c = 1 if not any(d1) else 2
        copnum[c] += 1
        rounds[len(h2)-1] += 1
        orders[N] += 1
        if c==2 and h2[0][1]==N*(N+1)//2:
            key = (N,h,-o,w,K)
            if best is None or key<best[0]:
                best = (key,n,induced_paths(f,4),hr,h1,h2)
    assert sum(copnum.values())==want
    print("hole/overlap",h,o,"checked",want,"actual cop numbers",dict(copnum),
          "round all unrestricted pairs empty",dict(sorted(rounds.items())),
          "order range",(min(orders),max(orders)),flush=True)
print("smallest witness found with c=2 and no dominating pair:",
      "(order,h,-overlap,actual word,clique masks),named order,P4 count,named-two,one,two",
      best,flush=True)
```
