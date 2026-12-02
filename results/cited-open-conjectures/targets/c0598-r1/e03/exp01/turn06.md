```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Independent replay: SAT over ONE possible outside vertex. No numpy, no
# inherited lists of extension types, and no ordered-triple tensor operations.
# Independently recognize P6 by connectedness and degree sequence on six vertices.
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

pairs = tuple(combinations(range(5), 2))
bad = [[] for _ in range(1024)]
for code in range(1024):
    H = [0]*5
    for i,(a,b) in enumerate(pairs):
        if code >> i & 1:
            H[a] |= 1<<b
            H[b] |= 1<<a
    for sig in range(32):
        rows = [t | ((sig>>i&1)<<5) for i,t in enumerate(H)] + [sig]
        if sorted(t.bit_count() for t in rows) != [1,1,2,2,2,2]:
            continue
        seen = todo = 1
        while todo:
            t = todo & -todo
            new = rows[t.bit_length()-1] & ~seen
            todo = (todo ^ t) | new
            seen |= new
        if seen == 63:
            bad[code].append(sig)
assert sum(map(len,bad)) == 360

def seed(mask):
    edges = [(0,1),(1,2),(2,3),(3,4),(0,5),(1,6),(2,7),(4,5),(4,6),(4,7)]
    edges += [e for j,e in enumerate(((5,6),(5,7),(6,7))) if mask>>j&1]
    g = [0]*8
    for a,b in edges:
        g[a] |= 1<<b
        g[b] |= 1<<a
    return tuple(g)

def clauses(g):
    for s in combinations(range(len(g)),5):
        code = sum((g[s[a]]>>s[b]&1)<<i for i,(a,b) in enumerate(pairs))
        for sig in bad[code]:
            yield [-(v+1) if sig>>j&1 else v+1 for j,v in enumerate(s)]

def add(g,m):
    return tuple(t|((m>>i&1)<<len(g)) for i,t in enumerate(g))+(m,)

root = frozenset([((0,1,2),4),((1,2,3),5),((0,2,3),6),((0,1,3),7)])
class Cutoff(Exception): pass

def verify(mask, budget):
    begin = monotonic()
    stats = Counter()
    leaves = Counter()
    maxorder = [0]
    example = []
    def visit(g,req,history):
        n = len(g)
        if monotonic()-begin > budget or n > 24:
            raise Cutoff
        maxorder[0] = max(maxorder[0],n)
        U = (1<<n)-1
        N = [t|1<<i for i,t in enumerate(g)]
        C = list(combinations_with_replacement(range(n),3))
        ix = {c:i for i,c in enumerate(C)}
        @lru_cache(None)
        def moves(c):
            return sorted({tuple(sorted(x)) for x in product(*(bits(N[i]) for i in c))})
        @lru_cache(None)
        def union(s):
            t = 0
            for v in bits(s):
                t |= N[v]
            return t
        with Solver(name='m22', bootstrap_with=clauses(g)) as sl:
            sl.add_clause([n,-n])
            def assumptions(r,d):
                return [r+1]+[-(v+1) for v in set(d)]
            @lru_cache(None)
            def possible(r,d):
                return r not in d and sl.solve(assumptions=assumptions(r,d))
            def models(r,d,cap):
                # Disjoint subcubes partitioned by the first bit differing
                # from a SAT witness. No blocking clauses persist between calls.
                result = []
                free = [v for v in range(n) if v!=r and v not in d]
                def descend(a,lo):
                    if len(result)>=cap or not sl.solve(assumptions=a):
                        return
                    m = sum(1<<(x-1) for x in sl.get_model() if x>0)
                    assert m < 1<<n and m>>r&1 and all(not (m>>v&1) for v in d)
                    result.append(m)
                    for j in range(lo,len(free)):
                        if len(result)>=cap: return
                        v = free[j]
                        lit = v+1 if m>>v&1 else -(v+1)
                        descend(a+[-lit],j+1)
                        a = a+[lit]
                descend(assumptions(r,d),0)
                assert len(result)==len(set(result))
                return sorted(result)

            # Retrograde: from destination D propagate "no safe reply" to
            # every predecessor C. Legal cop moves are reversible. Excluding
            # r in D is harmless: r is unsafe already at every predecessor.
            S = [U & ~(N[a]|N[b]|N[c]) for a,b,c in C]
            propagated = [0]*len(C)
            layer = 1
            while True:
                lost = [(c,r) for c,r in req if not (S[ix[c]]>>r&1)]
                if lost:
                    stats['dead'] += 1
                    leaves[layer] += 1
                    if not example: example.append((history,min(lost),layer))
                    return
                T = S.copy()
                for j,d in enumerate(C):
                    unexplained = U & ~(union(S[j]) | propagated[j] |
                                         (1<<d[0]) | (1<<d[1]) | (1<<d[2]))
                    failed = sum(1<<r for r in bits(unexplained) if not possible(r,d))
                    if failed:
                        propagated[j] |= failed
                        for c in moves(d): T[ix[c]] &= ~failed
                if T == S: break
                S = T
                layer += 1

            req = set(req)
            queue = sorted(req)
            force = []
            other = []
            for c,r in queue:
                for d in moves(c):
                    old = N[r] & S[ix[d]]
                    if any((d,s) in req for s in bits(old)): continue
                    if old and old.bit_count()==1 and not possible(r,d):
                        state = (d,old.bit_length()-1)
                        req.add(state)
                        queue.append(state)
                    elif not old:
                        assert possible(r,d)
                        force.append((r,d,c,old))
                    else:
                        other.append((r,d,c,old))
            options = force or [t for t in other
                                if not any((t[1],s) in req for s in bits(t[3]))]
            if not options:
                raise RuntimeError(("closed old winning set",mask,g,req))
            options.sort()
            cap = 2
            while True:
                candidates = []
                for r,d,c,old in options:
                    if old.bit_count()>=cap: continue
                    fresh = models(r,d,cap-old.bit_count())
                    size = len(fresh)+old.bit_count()
                    if size < cap:
                        candidates.append((size,r,d,c,old,fresh))
                        if size==1: break
                if candidates: break
                cap *= 2
            size,r,d,c,old,fresh = min(candidates)
        stats['branch'] += 1
        stats['old children'] += old.bit_count()
        for s in bits(old):
            visit(g,req|{(d,s)},history+((c,r,d,'old',s),))
        for m in fresh:
            visit(add(g,m),req|{(d,n)},history+((c,r,d,m),))
    cutoff=False
    try:
        visit(seed(mask),root,())
    except Cutoff:
        cutoff=True
    print("mask",mask,"cutoff",cutoff,"max order",maxorder[0],
          "internal nodes",stats['branch'],"leaves",stats['dead'],
          "old children",stats['old children'],"first losing layer histogram",sorted(leaves.items()),
          "seconds",round(monotonic()-begin,2),flush=True)
    if mask in (0,1): print("  example certificate branch",example,flush=True)

for k in (0,1,4,3,6,2,7):
    verify(k, 125 if k==7 else 20)
```
