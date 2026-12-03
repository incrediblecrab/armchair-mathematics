```python
from collections import defaultdict, Counter
from itertools import combinations, permutations, product
from math import prod
from pysat.solvers import Glucose4

# Local vertex 4*i+k denotes (a,b,c,d)[k] at index i.
V = sorted(set(range(20)) - {0, 8})
F = []
for i in range(5):
    j = (i + 1) % 5
    for u, v in ([(4*i, 4*i+k) for k in (1, 2, 3)] +
                 [(4*i+1, 4*j+1), (4*i+2, 4*j+3), (4*i+3, 4*j+2)]):
        if u in V and v in V:
            F.append(tuple(sorted((u, v))))
F.sort()
ports = [1, 2, 3, 9, 10, 11]
local = F + [(p, 20+t) for t, p in enumerate(ports)]
assert len(set(F)) == len(F) == 24

# First five fragments follow the outer cycle, next five the inner cycle,
# last five the spokes. In each ordered pair the first endpoint gets a_0.
H = ([(i, (i+1) % 5) for i in range(5)] +
     [(5+i, 5+(i+2) % 5) for i in range(5)] +
     [(i, 5+i) for i in range(5)])
inc = [sorted(h for h, e in enumerate(H) if v in e) for v in range(10)]
P = list(permutations(range(3)))
twists = [(P[0], p, q) for p, q in product(P, repeat=2)]
base = (0,) * 10

def graph(layout):
    E = []
    for h, ends in enumerate(H):
        lift = {u: 30+18*h+i for i, u in enumerate(V)}
        E.extend((lift[u], lift[v]) for u, v in F)
        for side, v in enumerate(ends):
            perm = twists[layout[v]][inc[v].index(h)]
            E.extend((lift[ports[3*side+k]], 3*v+perm[k]) for k in range(3))
    return E

def var(i, c):
    return 6*i+c+1

def solve(E, extra=()):
    at = defaultdict(set)
    for i, (u, v) in enumerate(E):
        at[u].add(i)
        at[v].add(i)
    adj = [(at[u] | at[v]) - {i} for i, (u, v) in enumerate(E)]
    with Glucose4() as s:
        for i, A in enumerate(adj):
            colors = [var(i, c) for c in range(6)]
            s.add_clause(colors)
            for x, y in combinations(colors, 2):
                s.add_clause([-x, -y])
            near = A.union(*(adj[j] for j in A))
            for j in near:
                if j > i:
                    for c in range(0 if j in A else 2, 6):
                        s.add_clause([-var(i, c), -var(j, c)])
        for lit in extra:
            s.add_clause([lit])
        if not s.solve():
            return None
        pos = set(s.get_model())
        return [next(c for c in range(6) if var(i, c) in pos) for i in range(len(E))]

def valid(E, w):
    if len(w) != len(E) or not set(w) <= set(range(6)):
        return False
    for c in range(6):
        edges = [e for e, k in zip(E, w) if k == c]
        U = {v for e in edges for v in e}
        if len(U) != 2*len(edges):
            return False
        if c >= 2 and sum(u in U and v in U for u, v in E) != len(edges):
            return False
    return True

def product_cover(w):
    masks = []
    for v in range(10):
        mask = 0
        for t in range(36):
            layout = list(base)
            layout[v] = t
            if valid(graph(layout), w):
                mask |= 1 << t
        masks.append(mask)
    sizes = [m.bit_count() for m in masks]
    print("compatible twists per vertex:", sizes, "product:", prod(sizes), flush=True)
    return sizes

E = graph(base)
assert len(E) == len({tuple(sorted(e)) for e in E}) == 450
assert Counter(v for e in E for v in e) == {v: 3 for v in range(300)}
w = solve(E)
if w is None:
    print("Identity unrestricted UNSAT; requires independent proof check.")
else:
    assert valid(E, w)
    print("Identity unrestricted SAT, class sizes:", [w.count(c) for c in range(6)])
    print("Identity word:", ''.join(map(str, w)))
    product_cover(w)

    # Seek a single frozen word covering the entire product. At each host
    # the outgoing cycle, incoming cycle and spoke get distinct join colors.
    # No internal edge touching a terminal may use the host's strong color 2.
    for out, incoming, spoke in [(0, 1, 2), (1, 2, 0)]:
        words = []
        for left, right in [(out, incoming), (spoke, spoke)]:
            extra = [var(24+t, (left, right)[t//3]) for t in range(6)]
            extra += [-var(i, 2) for i, (u, v) in enumerate(F)
                      if u in ports or v in ports]
            proto = solve(local, extra)
            if proto is None:
                print("Restricted prototype infeasible:", (left, right), flush=True)
                break
            assert valid(local, proto)
            words.append(proto)
        if len(words) == 2:
            frozen = words[0]*10 + words[1]*5
            assert valid(E, frozen)
            print("Local internal edge order:", F)
            print("Cycle / spoke words:", *(''.join(map(str, z)) for z in words))
            print("Full class sizes:", [frozen.count(c) for c in range(6)])
            sizes = product_cover(frozen)
            if sizes == [36]*10:
                print("FULL COVER:", 36**10, "normalized layouts; C(2,4)=450.")
                break
```
