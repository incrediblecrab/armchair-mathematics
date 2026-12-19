```python
from itertools import combinations, product
from pysat.solvers import Solver

C = range(4)

def guarded_rail(j):
    # Poles 0,1; rail vertices 2,...,j+2. Guard both triangles of each edge.
    N = [set() for _ in range(3*j + 3)]
    def edge(a,b):
        N[a].add(b)
        N[b].add(a)
    for i in range(j):
        a,b = 2+i,3+i
        edge(a,b)
        for p in (0,1):
            g = j+3+2*i+p
            edge(p,a)
            edge(p,b)
            for x in (p,a,b):
                edge(g,x)
    return N

def lit(v,c):
    return 4*v+c+1

def neighborhood_cnf(N):
    clauses = []
    for v,ns in enumerate(N):
        clauses.append([lit(v,c) for c in C])
        clauses.extend([-lit(v,c),-lit(v,d)] for c,d in combinations(C,2))
        r = min(len(ns),3)
        if r:
            for forbidden in combinations(C,r-1):
                clauses.append([lit(w,c) for w in ns for c in C if c not in forbidden])
    return clauses

for j in range(1,13):
    N = guarded_rail(j)
    with Solver(bootstrap_with=neighborhood_cnf(N)) as solver:
        rows = []
        for q in (0,1):
            actual = set()
            for a,b in product(C,repeat=2):
                if solver.solve(assumptions=[lit(0,0),lit(1,q),lit(2,a),lit(j+2,b)]):
                    model = set(solver.get_model())
                    col = [next(c for c in C if lit(v,c) in model) for v in range(len(N))]
                    assert all(len({col[w] for w in ns}) >= min(len(ns),3) for ns in N)
                    actual.add((a,b))
            allowed = set(C)-{0,q}
            expected = {(a,b) for a,b in product(allowed,repeat=2)
                        if ((j >= 2 or a != b) if q == 0 else ((a == b) == (j%2 == 0)))}
            assert actual == expected, (j,q,actual,expected)
            rows.append(' '.join(f'{a}{b}' for a,b in sorted(actual)))
        print(f'rail edges={j}: equal poles {{{rows[0]}}}; distinct poles {{{rows[1]}}}')

# Fan apex fixed at 0. A path with d edges has boundary tuple
# (first vertex, second vertex, penultimate vertex, last vertex).
# Only internal path vertices are tested; the junction tests come at gluing.
fan = {(a,b,a,b) for a,b in product(C,repeat=2)}
seen = {}
for d in range(1,65):
    key = frozenset(fan)
    if key in seen:
        print(f'fan relation at {d} edges equals that at {seen[key]} edges; deterministic recurrence')
        break
    seen[key] = d
    print(f'fan edges={d}: {len(fan)} boundary tuples')
    fan = {(a,b,y,z) for a,b,x,y in fan for z in C if len({x,0,z}) == 3}
```
