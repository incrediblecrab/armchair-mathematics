```python
from collections import Counter, deque
from itertools import combinations, permutations
from random import Random
from pysat.solvers import Minisat22, Glucose4

# Join IDs 0..40: surviving (a_i,b_j) in lexicographic order, then b_0 b_1.
Q = [(i, 8+j) for i in range(8) for j in range(6) if j != i % 6] + [(8, 9)]
J = len(Q)
base = tuple(tuple(e for e, uv in enumerate(Q) if v in uv) for v in range(14))
assert tuple(map(len, base)) == (5,)*8 + (7,)*6

def canon(r):
    k = r.index(min(r))
    t = tuple(r[k:]) + tuple(r[:k])
    return min(t, (t[0],) + t[:0:-1])

def expand(order):
    E = [(2*j, 2*j+1) for j in range(J)]
    rims = []
    for v, r in enumerate(order):
        p = [2*j + int(Q[j][1] == v) for j in r]
        rims.append(list(range(len(E), len(E)+len(p))))
        E.extend(zip(p, p[1:]+p[:1]))
    inc = [[] for _ in range(2*J)]
    for e, (u, v) in enumerate(E):
        inc[u].append(e)
        inc[v].append(e)
    assert len(E) == 123 and all(len(s) == 3 for s in inc)
    assert len({tuple(sorted(uv)) for uv in E}) == 123
    return E, rims, inc

def verify(E, colors, ordinary, total):
    assert len(colors) == len(E) and all(0 <= c < total for c in colors)
    for c in range(total):
        F = {i for i, x in enumerate(colors) if x == c}
        U = {v for i in F for v in E[i]}
        assert len(U) == 2*len(F)
        if c >= ordinary:
            assert {i for i, (u,v) in enumerate(E) if u in U and v in U} == F

def one(C, X):
    C.append(list(X))
    C.extend([-a, -b] for a, b in combinations(X, 2))

def class_I(order):
    E, _, inc = expand(order)
    C = []
    for e in range(len(E)):
        one(C, [3*e+c+1 for c in range(3)])
    for I in inc:
        for c in range(3):
            one(C, [3*e+c+1 for e in I])
    C.extend([3*e+c+1] for c, e in enumerate(inc[0]))
    with Minisat22(bootstrap_with=C) as s:
        if not s.solve():
            return False
        m = set(s.get_model())
        verify(E, [next(c for c in range(3) if 3*e+c+1 in m)
                   for e in range(len(E))], 3, 3)
        return True

def conflicts(E, inc):
    D1 = [(set(inc[u]) | set(inc[v])) - {e} for e,(u,v) in enumerate(E)]
    D2 = [(D1[e] | set().union(*(D1[f] for f in D1[e]))) - {e}
          for e in range(len(E))]
    return D1, D2

def components(H, V):
    remaining = set(V)
    out = []
    while remaining:
        q = [remaining.pop()]
        for x in q:
            new = H[x] & remaining
            remaining -= new
            q.extend(sorted(new))
        out.append(set(q))
    return out

def template(E, rims, D2):
    # For joins, variable j+1 means j is in R.
    # For rim edges, variable e+1 means e is a break.
    joins = set(range(J))
    H = [D2[j] & joins for j in range(J)]
    assert all(len(N) == 4 for N in H) and len(components(H, joins)) == 1
    C = [[-j-1,-k-1] for j in range(J) for k in sorted(H[j]) if j < k]
    for rim in rims:
        one(C, [e+1 for e in rim])
        for e in rim:
            F = sorted(D2[e] & joins)
            assert len(F) == 4
            # A selected break must see at least two selected joins.
            for triple in combinations(F, 3):
                C.append([-e-1] + [j+1 for j in triple])
            C.extend([-e-1,-f-1] for f in sorted(D2[e]) if f > e)
    # A pair of selected joins with a common H-neighbor certifies a last vertex.
    pairs = sorted({(x,y) for N in H for x,y in combinations(sorted(N),2)
                    if y not in H[x]})
    flags = []
    for t,(x,y) in enumerate(pairs, len(E)+1):
        flags.append(t)
        C.extend(([-t,x+1], [-t,y+1]))
    C.append(flags)
    cut_rounds = 0
    with Minisat22(bootstrap_with=C) as s:
        while s.solve():
            m = set(s.get_model())
            R = {j for j in joins if j+1 in m}
            V = joins-R
            comps = components(H,V)
            if len(comps) == 1:
                break
            cut_rounds += 1
            for A in comps:
                boundary = set().union(*(H[x] for x in A)) - A
                # If this entire separator stays in R, its neighbors on both
                # sides must stay outside R, so H-R cannot be connected.
                assert boundary and boundary <= R
                assert any(H[x] - (A | boundary) for x in boundary)
                s.add_clause([-x-1 for x in sorted(boundary)])
        else:
            return None, cut_rounds
    B = [next(e for e in rim if e+1 in m) for rim in rims]
    root = min(x for x in V if len(H[x] & R) >= 2)
    bfs = [root]
    seen = {root}
    for x in bfs:
        new = (H[x] & V) - seen
        bfs.extend(sorted(new))
        seen |= new
    assert seen == V
    color = [-1]*len(E)
    for x in R:
        color[x] = 2
    for x in reversed(bfs):
        color[x] = min(set(range(2,6)) - {color[y] for y in H[x]})
    for rim,e in zip(rims,B):
        color[e] = min(set(range(2,6)) - {color[j] for j in D2[e] & joins})
        p = rim.index(e)
        for t in range(1,len(rim)):
            color[rim[(p+t) % len(rim)]] = (t-1) % 2
    verify(E, color, 2, 6)
    return (color, sorted(R), [rim.index(e) for rim,e in zip(rims,B)], root), cut_rounds

def unrestricted(E, D1, D2):
    C = []
    for e in range(len(E)):
        one(C, [6*e+c+1 for c in range(6)])
        for c in range(6):
            C.extend([-6*e-c-1,-6*f-c-1]
                     for f in sorted(D1[e] if c < 2 else D2[e]) if f > e)
    with Glucose4(bootstrap_with=C, with_proof=True) as s:
        if not s.solve():
            return None, C, s.get_proof()
        m = set(s.get_model())
    color = [next(c for c in range(6) if 6*e+c+1 in m) for e in range(len(E))]
    verify(E, color, 2, 6)
    return color, C, None

orders = {base: "base"}
for v, r in enumerate(base):
    for tail in permutations(r[1:]):
        if tail[0] < tail[-1]:
            o = base[:v] + ((r[0],)+tail,) + base[v+1:]
            orders.setdefault(o, "one pentagon" if v < 8 else "one heptagon")
assert len(orders) == 2243
rng = Random(240218353)
for mode in ("star steps", "random"):
    n = 0
    while n < 512:
        o = []
        for r in base:
            if mode == "star steps":
                k = rng.randint(1, len(r)//2)
                o.append(canon([r[k*i % len(r)] for i in range(len(r))]))
            else:
                o.append(canon(rng.sample(r,len(r))))
        o = tuple(o)
        if o not in orders:
            orders[o] = mode
            n += 1

classes = {o: class_I(o) for o in orders}
print("3-edge classification (scheme, is_class_I):",
      sorted(Counter((orders[o], classes[o]) for o in orders).items()), flush=True)
stats, cuts, sizes = Counter(), Counter(), Counter()
samples = set()
for o in sorted(orders, key=classes.__getitem__):  # class II first
    E,rims,inc = expand(o)
    D1,D2 = conflicts(E,inc)
    result, rounds = template(E,rims,D2)
    cuts[rounds] += 1
    if result is None:
        color, cnf, proof = unrestricted(E,D1,D2)
        if color is None:
            print("FULL UNSAT; retain for independent proof check:",
                  "order",o,"variables",6*len(E),"clauses",len(cnf),
                  "proof lines",len(proof),flush=True)
            break
        status = "full SAT after template UNSAT"
    else:
        color,R,B,root = result
        sizes[len(R)] += 1
        status = "template SAT"
    stats[orders[o],classes[o],status] += 1
    key = ("base" if o == base else "other",classes[o],status)
    if key not in samples:
        samples.add(key)
        print("WITNESS",key,"order",("base" if o == base else o),
              "R, break offsets, root",None if result is None else (R,B,root),
              "join word","".join(map(str,color[:J])),
              "forward rim words",["".join(str(color[e]) for e in rim) for rim in rims],
              "class sizes",[color.count(c) for c in range(6)],flush=True)
print("OUTCOMES",sorted(stats.items()))
print("connectivity cut rounds histogram",sorted(cuts.items()))
print("returned |R| histogram",sorted(sizes.items()))
```
