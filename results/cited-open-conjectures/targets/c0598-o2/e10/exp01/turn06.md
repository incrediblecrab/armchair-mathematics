```python
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from collections import Counter
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def p6(g):
    def dfs(u, allowed, left):
        nb = g[u] & allowed
        if left == 1:
            return bool(nb)
        return any(dfs(w, allowed & ~g[u], left-1) for w in bits(nb))
    return any(dfs(u, ((1<<len(g))-1) ^ (1<<u), 5) for u in range(len(g)))

def append(g, m):
    return [s | ((m>>u&1)<<len(g)) for u,s in enumerate(g)] + [m]

def stars():
    # Independently regenerate the degree-six survivors. Once the three
    # pairs B,J,Y exhaust N(r), moving just one of the cops to either
    # member forces the other member to be safe. Thus each pair is
    # independent, J misses i, and Y misses x and i.
    base = [0]*10
    def edge(g,u,v):
        g[u] |= 1<<v
        g[v] |= 1<<u
    for u,v in [(0,1),(1,2),(2,4),(2,5),(1,6),(1,7),(0,8),(0,9)]:
        edge(base,u,v)
    for u in range(4,10):
        edge(base,3,u)
    opt = [(u,v) for u,v in combinations(range(4,10),2) if u//2 != v//2]
    found = set()
    for m in range(1<<len(opt)):
        g = base[:]
        for k in bits(m):
            edge(g,*opt[k])
        if max(s.bit_count() for s in g)>6 or p6(g):
            continue
        P = [s | 1<<u for u,s in enumerate(g)]
        if any(not (P[3] & ~(P[a]|P[b]|P[c])) for a,b,c in
               product(bits(P[0]),bits(P[1]),bits(P[2]))):
            continue
        orbit = []
        for f in range(8):
            pi = list(range(4))+[u^((f>>(u//2-2))&1) for u in range(4,10)]
            orbit.append(tuple(sum(1<<pi[v] for v in bits(g[pi[u]])) for u in range(10)))
        found.add(min(orbit))
    assert len(found)==4
    return sorted(found)

def test(g):
    # A row is the adjacency of one outside vertex to the entire star.
    # Work with distinct nonempty rows: repeats cannot supply new exits.
    # Capacity, part sizes, and pair incompatibilities are upper bounds
    # only. Thus UNSAT excludes every 24-vertex completion of this star.
    g = list(g)
    P = [s | 1<<u for u,s in enumerate(g)]
    cap = [6-s.bit_count() for s in g]
    rows = [m for m in range(1,1<<10) if not (m>>3&1)
            and m.bit_count()<=6 and all(cap[u] for u in bits(m))
            and not p6(append(g,m))]
    pool = IDPool()
    y = {m:pool.id(('row',m)) for m in rows}
    clauses = []
    def atmost(v,b):
        if len(v)>b:
            clauses.extend(CardEnc.atmost(v,b,vpool=pool).clauses)
    atmost([y[m] for m in rows if m&1],3)
    atmost([y[m] for m in rows if not m&1],11)
    for u in range(10):
        atmost([y[m] for m in rows if m>>u&1],cap[u])
    badpairs = 0
    for m,k in combinations(rows,2):
        bad = any(cap[u]<2 for u in bits(m&k))
        if not bad:
            h = append(g,m)
            bad = p6(append(h,k)) and (
                max(m.bit_count(),k.bit_count())==6 or p6(append(h,k | 1<<10)))
        if bad:
            badpairs += 1
            clauses.append([-y[m],-y[k]])
    # Minimality: N(u) subset N[w] cannot hold in the completed graph.
    foldclauses = 0
    for u,w in product(range(10),repeat=2):
        if u!=w and not g[u]&~P[w]:
            clauses.append([y[m] for m in rows if m>>u&1 and not (m>>w&1)])
            foldclauses += 1

    # Cops may move indefinitely, but only within this star. If the
    # robber reaches ANY safe outside vertex, award an immediate win.
    # Encode a post-fixed set containing ((v,x,i),r).
    C = list(combinations_with_replacement(range(10),3))
    ix = {c:j for j,c in enumerate(C)}
    starts = ix[0,1,2]
    safe = [1023 & ~(P[a]|P[b]|P[c]) for a,b,c in C]
    moves = [sorted({ix[tuple(sorted(d))] for d in product(bits(P[a]),bits(P[b]),bits(P[c]))})
             for a,b,c in C]
    V = {(j,u):pool.id(('V',j,u)) for j,s in enumerate(safe) for u in bits(s)}
    needed = {(d,u) for j,u in V for d in moves[j]}
    W = {k:pool.id(('W',*k)) for k in sorted(needed)}
    for j,u in V:
        clauses.extend([ -V[j,u], W[d,u] ] for d in moves[j])
    exits = {}
    for d,u in sorted(needed):
        D = sum(1<<z for z in set(C[d]))
        outs = [m for m in rows if m>>u&1 and not m&D]
        exits[d,u] = outs
        clauses.append([-W[d,u]] + [V[d,w] for w in bits(P[u]&safe[d])]
                       + [y[m] for m in outs])
    clauses.append([V[starts,3]])
    with Solver(name='cadical195',bootstrap_with=clauses) as s:
        ok = s.solve()
        def modelrows():
            sol = set(q for q in s.get_model() if q>0)
            return sorted(m for m in rows if y[m] in sol)
        if ok:
            # Remove dispensable types, to obtain a small reproducible
            # abstract survivor, not a purported graph completion.
            picked = set(modelrows())
            for m in sorted(picked):
                if m not in picked:
                    continue
                if s.solve(assumptions=[-y[k] for k in rows if k not in picked or k==m]):
                    picked = set(modelrows())
            R = safe[:]
            while True:
                F = []
                for j,mask in enumerate(R):
                    val = 0
                    for u in bits(mask):
                        if all((P[u]&R[d]) or any(m in picked for m in exits[d,u])
                               for d in moves[j]):
                            val |= 1<<u
                    F.append(val)
                if F==R:
                    break
                R=F
            assert R[starts]>>3&1
            sample = sorted(picked)
        else:
            sample = None
    return len(rows),badpairs,foldclauses,ok,sample

for k,g in enumerate(stars(),1):
    print("star",k,"adjacency masks",g,flush=True)
    print("outside types, incompatible pairs, fold requirements, local escape SAT, row witness:",
          test(g),flush=True)
```
