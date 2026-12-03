```python
from itertools import combinations, pairwise, islice
from math import comb
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Minisat22

seed = 0x67cc183e1f07ecfd8fd84fff3ffa7ff3ff81ffc04ffe0
E20 = list(combinations(range(20), 2))
E25 = list(combinations(range(25), 2))
red20 = {e for i, e in enumerate(E20) if seed >> i & 1}
cross = {(i, j): 1 + 13*i + j-12 for i in range(12) for j in range(12, 25)}

def cycle(t):
    a, b, c, d = t
    return ((a,b), (b,c), (c,d), (a,d))

def ap(t):
    p = [t[i//2] if i % 2 == 0 else t[-1-i//2] for i in range(len(t))]
    return [tuple(sorted(e)) for e in pairwise(p)]

assert not any(all(e in red20 for e in cycle(t)) for t in combinations(range(20), 4))
assert not any(all(e not in red20 for e in ap(t)) for t in combinations(range(20), 7))

def window(n, start, offset):
    return {(a+offset, b+offset) for a,b in combinations(range(n), 2)
            if (a+start, b+start) in red20}

left = [window(12, i, 0) for i in range(9)]
right = [window(13, j, 12) for j in range(8)]
print("Internal red edges by window start:", list(map(len,left)), list(map(len,right)))

def conflict_graph(fixed):
    g = nx.Graph()
    g.add_nodes_from(range(1,157))
    for t in combinations(range(25), 4):
        edges = cycle(t)
        if all(e in fixed or e in cross for e in edges):
            x, y = [cross[e] for e in edges if e in cross]
            g.add_edge(x, y)
    return g

def matching_cover(g):
    pairs = sorted(tuple(sorted(e)) for e in nx.max_weight_matching(g, maxcardinality=True))
    used = {x for p in pairs for x in p}
    return pairs + [(x,) for x in sorted(set(g)-used)]

def check_cover(g, groups):
    assert sorted(x for group in groups for x in group) == list(range(1,157))
    assert all(g.has_edge(x,y) for group in groups for x,y in combinations(group,2))

def clique_cover(g):
    remaining = set(g)
    groups = []
    while remaining:
        cand = remaining.copy()
        q = []
        while cand:
            v = max(cand, key=lambda x: (len(cand.intersection(g[x])), -x))
            q.append(v)
            cand.intersection_update(g[v])
        if len(q) < 3:
            break
        groups.append(tuple(q))
        remaining.difference_update(q)
    return groups + matching_cover(g.subgraph(remaining))

pending = []
bounds = []
matching_rejects = clique_rejects = 0
for i, L in enumerate(left):
    row = []
    for j, R in enumerate(right):
        fixed = L | R
        g = conflict_graph(fixed)
        groups = matching_cover(g)
        upper = len(fixed) + len(groups)
        if upper < 171:
            matching_rejects += 1
        else:
            alternative = clique_cover(g)
            if len(alternative) < len(groups):
                groups = alternative
            upper = len(fixed) + len(groups)
            if upper < 171:
                clique_rejects += 1
            else:
                pending.append((i,j,fixed,g,groups))
        check_cover(g, groups)
        row.append(upper)
    bounds.append(row)

print("Certified total-red upper bounds (left starts = rows, right starts = columns):")
for row in bounds:
    print(*row)
print("Rejected by matching / additional clique covers / pending:",
      matching_rejects, clique_rejects, len(pending), flush=True)

def blue_walks(red):
    def visit(p, lo, hi):
        if len(p) == 8:
            yield p
            return
        need = 8-len(p)
        low_turn = len(p) % 2 == 0
        choices = range(lo, hi-need+2) if low_turn else range(hi, lo+need-2, -1)
        for v in choices:
            if p and tuple(sorted((p[-1],v))) in red:
                continue
            yield from visit(p+(v,), v+1 if low_turn else lo, hi if low_turn else v-1)
    yield from visit((),0,24)

def solve_join(fixed, g, groups, deadline):
    pool = IDPool(start_from=157)
    clauses = [[-x,-y] for x,y in g.edges()]
    for v in range(25):
        cells = [x for e,x in cross.items() if v in e]
        cap = 14-sum(v in e for e in fixed)
        assert cap >= 0
        if cap < len(cells):
            clauses.extend(CardEnc.atmost(cells, bound=cap, vpool=pool,
                                          encoding=EncType.seqcounter).clauses)

    # Each conflict clique contains at most one red cell. Counting occupied
    # cliques therefore counts red crossing edges exactly.
    occupied = []
    for group in groups:
        if len(group) == 1:
            occupied.append(group[0])
        else:
            z = pool.id()
            clauses.append([-z, *group])
            clauses.extend([[-x,z] for x in group])
            occupied.append(z)
    clauses.extend(CardEnc.atleast(occupied, bound=171-len(fixed), vpool=pool,
                                   encoding=EncType.seqcounter).clauses)
    cuts = models = 0
    with Minisat22(bootstrap_with=clauses) as solver:
        while monotonic() < deadline:
            solver.conf_budget(10000)
            sat = solver.solve_limited()
            if sat is False:
                return "UNSAT", models, cuts
            if sat is None:
                continue
            models += 1
            positive = set(x for x in solver.get_model() if x > 0)
            red = fixed | {e for e,x in cross.items() if x in positive}
            assert len(red) >= 171 and max(sum(v in e for e in red) for v in range(25)) <= 14
            new = set()
            for walk in islice(blue_walks(red), 512):
                edges = [tuple(sorted(e)) for e in pairwise(walk)]
                assert edges == ap(sorted(walk)) and red.isdisjoint(edges)
                cl = tuple(sorted(cross[e] for e in edges if e in cross))
                assert cl
                new.add(cl)
            if new:
                for cl in sorted(new):
                    solver.add_clause(list(cl))
                cuts += len(new)
                continue
            mask = sum(1 << k for k,e in enumerate(E25) if e in red)
            decoded = {e for k,e in enumerate(E25) if mask >> k & 1}
            c4 = sum(all(e in decoded for e in cycle(t)) for t in combinations(range(25),4))
            p8 = sum(all(e not in decoded for e in ap(t)) for t in combinations(range(25),8))
            print("Candidate mask:", hex(mask), "red edges:", len(decoded),
                  "MC4:", c4, "/", comb(25,4), "AP8:", p8, "/", comb(25,8), flush=True)
            assert c4 == p8 == 0
            return "WITNESS", models, cuts
    return "UNKNOWN", models, cuts

end = monotonic() + 235
statuses = []
for k,(i,j,fixed,g,groups) in enumerate(pending):
    now = monotonic()
    result = solve_join(fixed,g,groups,now + max(0,end-now)/(len(pending)-k))
    statuses.append(result[0])
    print("Window starts (1-based):", i+1, j+1, "status/models/path cuts:", *result, flush=True)
    if result[0] == "WITNESS":
        break
print("Total certified exclusions:", matching_rejects+clique_rejects+statuses.count("UNSAT"),
      "/ 72; witnesses:", statuses.count("WITNESS"), "timeouts:", statuses.count("UNKNOWN"))
```
