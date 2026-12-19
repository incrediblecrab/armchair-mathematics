```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import isqrt
from shutil import which
import networkx as nx
import sympy as sp

# Exact symbolic checks of the deletion bounds, including the unbounded cases.
s = sp.sqrt
t = sp.symbols("t", positive=True)  # t = d-1
q = s(t)/(s(t+1) + s(t))
assert sp.simplify(sp.expand(
    (t*(s(t+1)/s(t)-1))*(s(t+1)+s(t)) - s(t)
)) == 0
# q < 1/2 because sqrt(t+1) > sqrt(t). This proves the sibling-leaf bound.
assert sp.simplify((s(t+1)-s(t))*(s(t+1)+s(t))) == 1
bounds = {
    "b=2, unscaled": s(2)-sp.Rational(3, 2),
    "b=3, scaled": s(2)-2 + q.subs(t, 2)*(1+(s(2)-1)/2),
    "b>=4, scaled": s(2)-2 + (1+(s(2)-1)/3)/2,
}
for name, value in bounds.items():
    assert value.is_negative is True
    print(name, "upper bound =", sp.radsimp(value), "< 0")
print("sibling leaf: retained increase times sqrt(d) <=", q, "< 1/2")

# Exhaust k=18, c=h>=5, at most seven branch vertices.
# Counts are marked configurations, not counts up to graph isomorphism.
K = 18
scale = 10**22

@lru_cache(None)
def interval(z):
    a = isqrt(scale**2 // z)
    return a, a + int(a*a*z != scale**2)

def sign(terms, constant=0):
    # Sign of constant + sum(a/sqrt(z)); no floating-point decisions.
    lo = hi = constant*scale
    for a, z in terms:
        l, u = interval(z)
        lo += a*(l if a >= 0 else u)
        hi += a*(u if a >= 0 else l)
    if lo > 0:
        return 1
    if hi < 0:
        return -1
    if lo == hi:
        return 0
    coeff = Counter()
    for a, z in terms:
        coeff[z] += a
    expr = constant + sum(a/s(z) for z, a in coeff.items() if a)
    return int(sp.sign(sp.simplify(expr)))

def compositions(total, size):
    if size == 1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in compositions(total-i, size-1):
                yield (i,) + rest

def screen(E, degree, L, cyclic, p):
    adjdeg = [[] for _ in degree]
    rt = []
    for (u, v), length in zip(E, L):
        a, b = degree[u], degree[v]
        if length == 1:
            rt.append((2, a*b))
            adjdeg[u].append(b)
            adjdeg[v].append(a)
        else:
            rt.extend(((2, 2*a), (2, 2*b)))
            adjdeg[u].append(2)
            adjdeg[v].append(2)
    n = len(degree) + L.count(2)
    # S > p-2 is necessary. For this test, lengths 2 and 3 give identical S.
    if sign(rt, -(n-p+2)) >= 0:
        return "leaf-bound"
    for j in cyclic:
        u, v = E[j]
        a, b = degree[u], degree[v]
        delta = [(-1, a*b)]
        for x, y in ((u, v), (v, u)):
            d = degree[x]
            others = adjdeg[x].copy()
            others.remove(degree[y])
            for w in others:
                delta.extend(((1, (d-1)*w), (-1, d*w)))
        if sign(delta) <= 0:
            return "cycle-deletion"
    return "survives"

counts = Counter()
best = None
witness = None
for H in nx.graph_atlas_g():
    b = len(H)
    m = H.number_of_edges()
    p = K-m
    if b < 1 or p < 0 or m-b+1 < 5 or not nx.is_connected(H):
        continue
    base = list(H.edges())
    bridge_set = {tuple(sorted(e)) for e in nx.bridges(H)}
    bridges = [j for j, e in enumerate(base) if tuple(sorted(e)) in bridge_set]
    cyclic = [j for j in range(m) if j not in bridges]
    low = tuple(max(0, 3-H.degree(v)) for v in range(b))
    if sum(low) > p:
        continue
    counts[b, "cores"] += 1
    for extra in compositions(p-sum(low), b):
        pend = tuple(x+y for x, y in zip(low, extra))
        E = base.copy()
        degree = [H.degree(v)+pend[v] for v in range(b)] + [1]*p
        first = []
        for v, num in enumerate(pend):
            if num:
                first.append(len(E))
            for _ in range(num):
                E.append((v, b+len(E)-m))

        # Simultaneously maximize S and every cycle-edge deletion change:
        # subdivide branch bridges, keep one pendant edge direct per support.
        # For S this follows from S_direct-S_subdivided =
        # -2*(1/sqrt(a)-1/sqrt(2))*(1/sqrt(b)-1/sqrt(2)).
        # For deletion, each retained-neighbor reciprocal has positive coefficient.
        extreme = [1]*m + [2]*p
        for j in bridges:
            extreme[j] = 2
        for j in first:
            extreme[j] = 1
        status = screen(E, degree, extreme, cyclic, p)
        counts[b, "extreme:"+status] += 1
        if status != "survives":
            continue

        for marking in product((1, 2), repeat=len(bridges)+len(first)):
            L = extreme.copy()
            for j, length in zip(bridges+first, marking):
                L[j] = length
            if L != extreme and screen(E, degree, L, cyclic, p) != "survives":
                continue
            counts[b, "surviving markings"] += 1
            sub = [j for j, length in enumerate(L) if length == 2]
            for lengths in product((2, 3), repeat=len(sub)):
                LL = L.copy()
                for j, length in zip(sub, lengths):
                    LL[j] = length
                G = nx.Graph()
                nxt = len(degree)
                for (u, v), length in zip(E, LL):
                    chain = [u] + list(range(nxt, nxt+length-1)) + [v]
                    nx.add_path(G, chain)
                    nxt += length-1
                ecc = tuple(nx.eccentricity(G, v) for v in range(nxt))
                rad = min(ecc)
                pairs = Counter(tuple(sorted((G.degree(u), G.degree(v))))
                                for u, v in G.edges())
                terms = [(a, x*y) for (x, y), a in pairs.items()]
                counts[b, "eccentricity tests"] += 1
                if best is None or sign(terms + [(-a, z) for a, z in best[0]],
                                        best[1]-rad) < 0:
                    best = (terms, rad)
                    witness = (sorted(tuple(sorted(e)) for e in G.edges()),
                               dict(sorted(pairs.items())), ecc)
                if sign(terms, -rad) < 0:
                    counts[b, "violations"] += 1

for b in sorted({b for b, stage in counts}):
    print("branch vertices", b, {stage: n for (bb, stage), n in counts.items() if bb == b})
if best is not None:
    print("least tested R-rad =", sp.simplify(sum(a/s(z) for a, z in best[0])-best[1]))
    print("edges, degree pairs, eccentricities:", witness)
print("total eccentricity tests:", sum(n for (_, key), n in counts.items()
                                       if key == "eccentricity tests"))
print("total violations:", sum(n for (_, key), n in counts.items() if key == "violations"))
print("larger-core generator:", which("geng") or which("nauty-geng"))
```
