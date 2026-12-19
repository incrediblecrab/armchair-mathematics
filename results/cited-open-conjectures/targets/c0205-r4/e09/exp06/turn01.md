```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4

start = monotonic()
V = tuple(range(9))
X, S, Y = {1, 3, 4, 8}, {0, 6}, {2, 5, 7}
plant = (1, 5)
E = [(u, v) for u in V for v in V if u != v
     and (u not in X or v not in Y or (u, v) == plant)]
ei = {e: i for i, e in enumerate(E)}
pbit = 1 << ei[plant]
rows = [sum(1 << i for i, (a, b) in enumerate(E) if a == v) for v in V]
cols = [sum(1 << i for i, (a, b) in enumerate(E) if b == v) for v in V]
full = 511

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def mask(xs):
    return sum(1 << v for v in xs)

# T = exits from A, H = entrances to A. B has the reversed bag constraints.
group = []
for a, b, c in product(permutations((3, 4, 8)), permutations((0, 6)),
                       permutations((2, 7))):
    g = list(V)
    for i, j in zip((3, 4, 8, 0, 6, 2, 7), a + b + c):
        g[i] = j
    group.append([mask(g[i] for i in bits(m)) for m in range(512)])
orbits = Counter()
for t in combinations(V, 3):
    for h in combinations(sorted(set(V) - Y), 3):
        T, H = mask(t), mask(h)
        orbits[min((g[T], g[H]) for g in group)] += 1
print("port orbits and labeled pairs:", len(orbits), sum(orbits.values()), flush=True)

# For an internal cut (U,K,W), failing connectivity or witnessing an internal
# arc requires |K| + min(|T intersect U|, |H intersect W|) <= 2.
# Sufficiency for blocking exterior detours: delete the opposite endpoints
# in B of the smaller set. Necessity in a strongly 3-connected splice:
# if b deletions are in B and both sets have size > b, some U-exit enters
# surviving B. From there one can reach a W-entrance inside B: otherwise
# deleting the b vertices and the A-heads of the other 3-|H intersect W|
# entrances would disconnect the ORIGINAL digraph using at most two deletions.
cuts = []
for K in range(512):
    k = K.bit_count()
    if k > 2:
        continue
    rem = full ^ K
    U = (rem - 1) & rem
    while U:
        W = rem ^ U
        C = sum(1 << i for i, (u, v) in enumerate(E) if U >> u & 1 and W >> v & 1)
        if not (C & pbit):
            cuts.append((U, W, 2-k, C))
        U = (U - 1) & rem

def minimal_cuts(T, H):
    cs = sorted({C for U, W, b, C in cuts
                 if min((T & U).bit_count(), (H & W).bit_count()) <= b},
                key=lambda C: (C.bit_count(), C))
    contain = [0] * len(E)
    for j, C in enumerate(cs):
        for i in bits(C):
            contain[i] |= 1 << j
    discard = 0
    out = []
    for j, C in enumerate(cs):
        if discard >> j & 1:
            continue
        out.append(C)
        sup = (1 << len(cs)) - 1
        for i in bits(C):
            sup &= contain[i]
        discard |= sup
    return out

def solve(T, H, budget):
    cs = minimal_cuts(T, H)
    M = len(E)
    oh = [M + 1 + i for i in V]
    ih = [M + 10 + i for i in V]
    top = M + 18
    f = [[ei[plant]+1], [oh[1]], [ih[5]]]
    for v in V:
        f.append([oh[v], ih[v]])
        for support, ext, high in ((rows[v], T >> v & 1, oh[v]),
                                   (cols[v], H >> v & 1, ih[v])):
            ls = [i+1 for i in bits(support)]
            for q in combinations(ls, len(ls)-(3-ext)+1):
                f.append(list(q))
            for q in combinations(ls, len(ls)-(4-ext)+1):
                f.append([-high, *q])
            for q in combinations(ls, 4-ext):
                f.append([high, *(-a for a in q)])
    wit = [[] for _ in E]
    for C in cs:
        ll = list(bits(C))
        f.append([i+1 for i in ll])
        # F contains the arcs that could be heavy sole crossings, even in
        # the maximal allowed graph with every other crossing switched off.
        F = C
        for v in V:
            do = (rows[v] & ~C).bit_count() + (T >> v & 1)
            di = (cols[v] & ~C).bit_count() + (H >> v & 1)
            if min(do, di) < 3:
                F = 0
                break
            if do == di == 3:
                F &= rows[v] | cols[v]
            if do == 3 and v == 1:
                F &= rows[v]
            if di == 3 and v == 5:
                F &= cols[v]
        if not F:
            continue
        top += 1
        z = top
        for i in bits(F):
            wit[i].append(z)
        for i in bits(C ^ F):
            f.append([-z, -(i+1)])
        for i, j in combinations(bits(F), 2):
            f.append([-z, -(i+1), -(j+1)])
    for i, (u, v) in enumerate(E):
        if (u, v) != plant:
            f.append([-(i+1), -oh[u], -ih[v], *wit[i]])
    with Glucose4(bootstrap_with=f) as sat:
        sat.conf_budget(budget)
        ans = sat.solve_limited()
        obj = None
        if ans:
            model = set(sat.get_model())
            obj = [e for i, e in enumerate(E) if i+1 in model]
        return ans, obj, sat.accum_stats()["conflicts"]

def verify_splice(local, T, H):
    arcs = (local + [(9+v, 9+u) for u, v in local]
            + [(u, 9+u) for u in bits(T)] + [(9+u, u) for u in bits(H)])
    out = [mask(v for a, v in arcs if a == u) for u in range(18)]
    inc = [mask(a for a, v in arcs if v == u) for u in range(18)]
    allv = (1 << 18)-1
    deletions = [mask(s) for j in range(3) for s in combinations(range(18), j)]
    def reach(adj, u, allowed):
        seen = todo = 1 << u
        while todo:
            b = todo & -todo
            todo ^= b
            new = adj[b.bit_length()-1] & allowed & ~seen
            todo |= new
            seen |= new
        return seen
    degrees = [(inc[u].bit_count(), out[u].bit_count()) for u in range(18)]
    checks = 0
    for s in deletions:
        allowed = allv ^ s
        root = (allowed & -allowed).bit_length()-1
        checks += reach(out, root, allowed) == reach(inc, root, allowed) == allowed
    cert = []
    for u, v in arcs:
        out[u] ^= 1 << v
        for s in deletions:
            if s.bit_count() != 2 or s & ((1 << u) | (1 << v)):
                continue
            r = reach(out, u, allv ^ s)
            if not (r >> v & 1):
                cert.append((u, v, tuple(bits(s)), r))
                break
        out[u] ^= 1 << v
    print("full splice: adjacency masks", out, "degrees (in,out)", degrees,
          "connectivity", checks, "/", len(deletions), "critical", len(cert), "/", len(arcs),
          flush=True)
    if (checks == 172 and len(cert) == len(arcs)
        and all(min(d) >= 3 and d != (3, 3) for d in degrees)):
        print("COUNTEREXAMPLE; witnesses (tail,head,deleted pair,reachable mask):", cert)
        return True
    return False

counts, weights = Counter(), Counter()
unknown = []
order = sorted(orbits, key=lambda x: (-orbits[x], x))
for j, (T, H) in enumerate(order):
    if monotonic()-start > 265:
        break
    ans, obj, conflicts = solve(T, H, 5000)
    status = {True: "SAT", False: "UNSAT", None: "UNKNOWN"}[ans]
    counts[status] += 1
    weights[status] += orbits[T, H]
    if ans is None:
        unknown.append((T, H))
    if ans:
        print("local solution", T, H, obj, flush=True)
        if verify_splice(obj, T, H):
            break
    if (j+1) % 20 == 0:
        print("progress", j+1, dict(counts), "seconds", round(monotonic()-start, 1), flush=True)
print("completed", sum(counts.values()), "/", len(order), "orbits", dict(counts),
      "labeled weights", dict(weights), "unknown masks", unknown, flush=True)
```
