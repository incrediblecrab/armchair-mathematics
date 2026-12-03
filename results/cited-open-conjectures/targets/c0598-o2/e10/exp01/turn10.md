```python
from collections import Counter
from itertools import combinations, product

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length() - 1
        m ^= z

def edge(g, a, b):
    g[a] |= 1 << b
    g[b] |= 1 << a

def p6(g):
    def dfs(u, allowed, left):
        nb = g[u] & allowed
        if left == 1:
            return bool(nb)
        return any(dfs(w, allowed & ~g[u], left-1) for w in bits(nb))
    return any(dfs(u, ((1 << len(g))-1) ^ (1 << u), 5) for u in range(len(g)))

def append(g, m):
    return [s | ((m >> u & 1) << len(g)) for u,s in enumerate(g)] + [m]

# Project any surviving play onto an ORDERED pair a,b:
# i->a, then robber r->b. Keep witnesses for BOTH a and b at r.
# In each of J and Y prefer a common witness; if none exists, the
# two witnesses necessarily see opposite ends of (a,b).
def motifs():
    for splitJ,splitY in product(range(2),repeat=2):
        J = list(range(6,7+splitJ))
        Y = list(range(7+splitJ,8+splitJ+splitY))
        n = Y[-1]+1
        base = [0]*n
        for a,b in [(0,1),(1,2),(2,4),(2,5),(3,4),(3,5)]:
            edge(base,a,b)
        for W,hub in ((J,1),(Y,0)):
            for w in W:
                edge(base,3,w)
                edge(base,hub,w)
            if len(W)==2:
                edge(base,W[0],5)
                edge(base,W[1],4)
        opt = list(combinations(J+Y,2))
        for E in range(1<<len(opt)):
            g = base[:]
            for k in bits(E):
                edge(g,*opt[k])
            if not p6(g):
                yield splitJ,splitY,E,g

def check():
    hist = Counter()
    survivors = {}
    for j,y,E,g in motifs():
        n = len(g)
        P = [s | 1<<u for u,s in enumerate(g)]
        moves = sorted({tuple(sorted(d)) for d in product(*(bits(P[u]) for u in (0,1,4)))})
        moves = [(D,sum(1<<u for u in set(D)),P[D[0]]|P[D[1]]|P[D[2]]) for D in moves]
        # All potentially helpful outside rows. Crucially, unlike the full
        # N(r) census, an unlisted vertex here IS allowed to see r.
        rows = [m for m in range(1<<n) if (m>>5&1) and not p6(append(g,m))]
        for d in (6,7,8,9,None):
            k = j,y,d
            if d is not None and max(s.bit_count() for s in g)>d:
                continue
            hist[k,'motifs'] += 1
            allow = rows
            if d is not None:
                sat = sum(1<<u for u,s in enumerate(g) if s.bit_count()==d)
                allow = [m for m in rows if not m&sat and m.bit_count()<=d]
            # A legal completion must actually supply a safe reply at b for
            # every second move. Missing votes may not be borrowed from r.
            uncovered = [(D,occ) for D,occ,guard in moves if not P[5]&~guard]
            if any(not any(not m&occ for m in allow) for _,occ in uncovered):
                continue
            hist[k,'possible_b'] += 1
            # A sharper, still necessary test: select mutually compatible
            # rows, respecting their cumulative load. Distinct identical
            # rows never help these existential demands.
            from pysat.solvers import Solver
            from pysat.card import CardEnc
            from pysat.formula import IDPool
            pool = IDPool()
            var = {m:pool.id(('row',m)) for m in allow}
            cnf = [[var[m] for m in allow if not m&occ] for _,occ in uncovered]
            if d is not None:
                for u,s in enumerate(g):
                    xs = [var[m] for m in allow if m>>u&1]
                    cap = d-s.bit_count()
                    if len(xs)>cap:
                        cnf.extend(CardEnc.atmost(xs,cap,vpool=pool).clauses)
            # Add induced-path incompatibilities lazily on the selected rows.
            with Solver(name='cadical195',bootstrap_with=cnf) as S:
                while S.solve():
                    truth = set(z for z in S.get_model() if z>0)
                    chosen = [m for m in allow if var[m] in truth]
                    bad = []
                    for s,t in combinations(chosen,2):
                        h = append(g,s)
                        if (p6(append(h,t)) and
                            ((d is not None and max(s.bit_count(),t.bit_count())==d)
                             or p6(append(h,t|1<<n)))):
                            bad.append([-var[s],-var[t]])
                    if not bad:
                        hist[k,'possible_together'] += 1
                        survivors.setdefault(k,(E,g,chosen))
                        break
                    S.append_formula(bad)
    for d in (6,7,8,9,None):
        for j,y in product(range(2),repeat=2):
            k = j,y,d
            print("degree, split J, split Y; P6-free ordered motifs, individually feasible b, jointly feasible b:",
                  d,j,y,*[hist[k,s] for s in ('motifs','possible_b','possible_together')])
        w = next((survivors[j,y,d] for j,y in product(range(2),repeat=2)
                  if (j,y,d) in survivors),None)
        print("first abstract second-reply survivor (edge mask, motif adjacency, additional rows):",w)
check()
```
