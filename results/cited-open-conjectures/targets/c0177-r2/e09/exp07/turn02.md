```python
from collections import Counter, deque
from itertools import combinations, product
from pysat.solvers import Solver

ch = [(0,2), (1,3), (4,6), (8,10), (11,13), (12,14)]
fixed = [(u,(u+1)%16) for u in range(16)] + [(5,9),(7,15)]
minimal = [15,30,39,51,57,60]
radii = (1,1,2,3)

def lift(q, shifts):
    n = 16*q
    adj = [[] for _ in range(n)]
    for (u,v), s in [(e,0) for e in fixed] + list(zip(ch,shifts)):
        for i in range(q):
            a, b = 16*i+u, 16*((i+s)%q)+v
            adj[a].append(b)
            adj[b].append(a)
    assert all(len(set(ns)) == 3 and u not in ns for u,ns in enumerate(adj))
    seen = {0}
    queue = deque([0])
    while queue:
        for v in adj[queue.popleft()]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    assert len(seen) == n
    return adj

def clauses(adj):
    for u,ns in enumerate(adj):
        x = [4*u+c+1 for c in range(4)]
        yield x
        for a,b in combinations(x,2):
            yield [-a,-b]
        seen = {u}
        layer = {u}
        for d in (1,2,3):
            layer = {v for w in layer for v in adj[w]} - seen
            seen.update(layer)
            for v in layer:
                if v > u:
                    for c in range(4):
                        if d <= radii[c]:
                            yield [-x[c],-(4*v+c+1)]

def verify(adj, col):
    # Independent check: visit every walk of each forbidden length.
    for u,ns in enumerate(adj):
        c = col[u]
        for v in ns:
            assert col[v] != c
            if c >= 2:
                for w in adj[v]:
                    assert w == u or col[w] != c
                    if c == 3:
                        for z in adj[w]:
                            assert z == u or col[z] != c

for q in (2,3,5):
    totals = Counter()
    for k in (4,5,6):
        part = Counter()
        for inds in combinations(range(6),k):
            mask = sum(1 << j for j in inds)
            if not any(mask & m == m for m in minimal):
                continue
            # Sheet relabelling i -> a*i multiplies all shifts by a.
            # For these primes every orbit has exactly one first shift 1.
            for tail in product(range(1,q), repeat=k-1):
                shifts = [0]*6
                for j,s in zip(inds,(1,)+tail):
                    shifts[j] = s
                adj = lift(q,shifts)
                with Solver(name="g4", bootstrap_with=clauses(adj)) as solver:
                    sat = solver.solve()
                    if sat:
                        pos = {x for x in solver.get_model() if x > 0}
                        col = []
                        for u in range(len(adj)):
                            c, = [c for c in range(4) if 4*u+c+1 in pos]
                            col.append(c)
                        verify(adj,col)
                        if (q,shifts) in [(2,[1,1,1,1,0,0]), (5,[1,2,3,4,1,2])]:
                            print("witness",q,shifts,
                                  ["".join(map(str,col[16*i:16*i+16])) for i in range(q)],
                                  flush=True)
                    else:
                        print("UNSAT candidate: q, shifts",q,shifts,flush=True)
                part[sat] += 1
        totals.update(part)
        print("q",q,"support size",k,"normalized SAT/UNSAT",part[True],part[False],
              "labelled SAT/UNSAT",(q-1)*part[True],(q-1)*part[False],flush=True)
    assert (q-1)*sum(totals.values()) == 6*(q-1)**4 + 6*(q-1)**5 + (q-1)**6
```
