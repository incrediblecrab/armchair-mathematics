```python
from itertools import combinations, product, pairwise
from math import comb
import numpy as np
from pysat.solvers import Solver

n = 24
edges = list(combinations(range(n), 2))
S = np.fromiter(combinations(range(n), 8), dtype=np.dtype((np.uint8, (8,))),
                count=comb(n, 8))
identity = (0, 7, 1, 6, 2, 5, 3, 4)
orientations = (identity, tuple(7-i for i in identity))

def audit(blue):
    I = R = C = 0
    for a,b,c,d,e,f,g,h in combinations(range(n), 8):
        I += not any(blue[x,y] for x,y in pairwise((a,h,b,g,c,f,d,e)))
        R += not any(blue[x,y] for x,y in pairwise((h,a,g,b,f,c,e,d)))
    for a,b,c,d in combinations(range(n), 4):
        C += int(blue[a,b] and blue[b,c] and blue[c,d] and blue[a,d])
    return I, R, C

def test(ks):
    L = [1+i//6 for i in range(n)]
    for t,k in zip((6,12,18), ks):
        L[t-k:t+k] = L[t:t+k] + L[t-k:t]
    E = np.zeros((n,n), dtype=np.int16)  # 0 fixed red, -1 fixed blue, positive SAT ID
    for v,(i,j) in enumerate(edges, 1):
        d = L[j]-L[i]
        E[i,j] = E[j,i] = v if d in (1,3) else (-1 if d == 2 else 0)
    free = sum(L[j]-L[i] == 1 for i,j in edges)
    assert free == 108-sum(k*k for k in ks)

    with Solver(name='g4') as sat:
        for j in range(n):
            if L[j] > 1:
                sat.add_clause([int(E[i,j]) for i in range(j) if L[i] == L[j]-1])

        fresh = len(edges)
        for i,j in edges:
            if L[j]-L[i] != 3:
                continue
            close = int(E[i,j])
            paths = []
            for u,v in combinations(range(i+1,j), 2):
                if (L[u],L[v]) != (2,3):
                    continue
                xyz = [int(E[i,u]), int(E[u,v]), int(E[v,j])]
                fresh += 1
                p = fresh
                paths.append(p)
                for x in xyz:
                    sat.add_clause([-p,x])
                sat.add_clause([p]+[-x for x in xyz])
                sat.add_clause([-p,-close])
            sat.add_clause([close]+paths)

        # Each surviving row is one paper-definition red-copy avoidance clause.
        # Add short clauses first; UNSAT of any prefix excludes the full word.
        rows = []
        for order in orientations:
            A = np.stack([E[S[:,u],S[:,v]] for u,v in pairwise(order)], axis=1)
            A = A[(A >= 0).all(axis=1)]
            A.sort(axis=1)
            rows.append(A)
        A = np.concatenate(rows)
        widths = np.count_nonzero(A, axis=1)
        added = []
        for w in range(8):
            group = A[widths == w, 7-w:]
            if not len(group):
                added.append(0)
            elif w == 0:
                sat.add_clause([])
                added.append(1)
            else:
                clauses = np.unique(group, axis=0)
                added.append(len(clauses))
                for clause in clauses:
                    sat.add_clause(clause.tolist())
            if not added[-1] and w < 7:
                continue
            sat.conf_budget(3000 if w < 7 else 150000)
            status = sat.solve_limited()
            if status is False:
                print(ks, ''.join(map(str,L)), 'adjacent bits', free,
                      'UNSAT; distinct red clauses by width 0..%d:' % w, added, flush=True)
                return
        if status is None:
            print(ks, 'UNKNOWN (conflict budget); clauses', added, flush=True)
            return
        positive = {x for x in sat.get_model() if x > 0}
        blue = {(i,j): bool(E[i,j] == -1 or int(E[i,j]) in positive) for i,j in edges}
        blue.update({(j,i):blue[i,j] for i,j in edges})
        ranks = [1]*n
        for j in range(n):
            ranks[j] = 1+max((ranks[i] for i in range(j) if blue[i,j]), default=0)
        assert ranks == L
        bits = ''.join(str(int(blue[i,j])) for i,j in edges)
        counts = audit(blue)
        print(ks, 'SAT; lexicographic bits (1=blue)', bits, '(I,R,C)', counts, flush=True)
        assert counts == (0,0,0)

for ks in product((1,2), repeat=3):
    test(ks)
```
