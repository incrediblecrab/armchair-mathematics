```python
from fractions import Fraction
from itertools import combinations
from math import comb
import networkx as nx

S = 10**12

def distance_product(p, x):
    # Parents precede children. Each nonroot subtree contributes once to the root row.
    s = x.copy()
    for v in range(len(p) - 1, 0, -1):
        s[p[v]] += s[v]
    y = [sum(s[1:])] + [0] * (len(p) - 1)
    for v in range(1, len(p)):
        y[v] = y[p[v]] + s[0] - 2*s[v]
    return y

def bracket(p, cutoff=None):
    # Return lo/S <= rho < hi/S, or prove rho >= cutoff/S.
    x = [1] * len(p)
    for k in range(180):
        y = distance_product(p, x)
        if k == 0 and cutoff is not None and S*sum(y) >= cutoff*len(p):
            return None  # all-ones Rayleigh quotient
        a = [S*v//u for v, u in zip(y, x)]
        lo, hi = min(a), max(a) + 1
        if cutoff is not None and lo >= cutoff:
            return None
        if hi - lo <= 2:
            return lo, hi
        x = y
    raise ArithmeticError("radius interval did not converge")

def greedy_parents(degrees):
    p = [-1]
    for u, d in enumerate(degrees):
        p.extend([u] * (d - (u != 0)))
    assert len(p) == len(degrees) and all(0 <= p[v] < v for v in range(1, len(p)))
    return p

def subdivided_parents(b, edges, marked):
    n = 2*b + 5
    adj = [[] for _ in range(n)]
    def join(u, v):
        adj[u].append(v)
        adj[v].append(u)
    z = 2*b + 2
    for i, (u, v) in enumerate(edges):
        if i in marked:
            join(u, z)
            join(z, v)
            z += 1
        else:
            join(u, v)
    assert z == n
    order, p, seen = [0], [-1], {0}
    for i, u in enumerate(order):
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                order.append(v)
                p.append(i)
    assert len(p) == n
    return p

def first_separator(p, c):
    x, w = [1]*len(p), [1]*len(c)
    for k in range(180):
        y, z = distance_product(p, x), distance_product(c, w)
        tr = [Fraction(a, d) for a, d in zip(y, x)]
        cr = [Fraction(a, d) for a, d in zip(z, w)]
        if min(tr) > max(cr):
            return f"k={k}: U(C)={max(cr)} < L(T)={min(tr)}"
        if max(tr) < min(cr):
            return f"k={k}: U(T)={max(tr)} < L(C)={min(cr)}"
        x, w = y, z
    raise ArithmeticError("no strict separator")

records = {r: [] for r in (1, 2, 3)}
tot_raw = [0]*4
tot_iso = [0]*4
print("Gap endpoints below are integer multiples of 1/10^12; gap = rho(T)-rho(C).")
for b in range(4, 11):
    n = 2*b + 5
    c = [-1, 0, 0, 0] + [(v-2)//2 for v in range(4, n)]
    cl, ch = bracket(c)
    gp = greedy_parents([3]*b + [2]*3 + [1]*(b+2))
    wbound = Fraction(sum(distance_product(gp, [1]*n)), n)
    raw, iso = [0]*4, [0]*4
    low, high, witness = [None]*4, [None]*4, [None]*4
    cores = 0

    for core in nx.nonisomorphic_trees(b):
        if max(dict(core.degree()).values()) > 3:
            continue
        cores += 1
        internal = tuple(sorted(tuple(sorted(e)) for e in core.edges()))
        edge_id = {e:i for i,e in enumerate(internal)}
        edges = list(internal)
        z = b
        for u in range(b):
            for _ in range(3 - core.degree(u)):
                edges.append((u, z))
                z += 1
        assert z == 2*b + 2 and len(edges) == 2*b + 1

        def template(u, parent):
            return (u, tuple((edge_id[tuple(sorted((u,v)))], template(v,u))
                             for v in core[u] if v != parent))
        templates = [template(u, -1) for u in nx.center(core)]
        seen = set()
        for marked in combinations(range(len(edges)), 3):
            r = sum(i < b-1 for i in marked)
            if r == 0:
                continue
            raw[r] += 1
            pend = tuple(edges[i][0] for i in marked if i >= b-1)

            # Canonicalize the entire marked triple. Suppressing degree-2
            # vertices recovers the skeleton. At each core vertex the pendant
            # siblings are interchangeable, but their marked multiplicity matters.
            def encode(t):
                u, branches = t
                return (pend.count(u), tuple(sorted((i in marked, encode(sub))
                                                     for i, sub in branches)))
            sig = min(encode(t) for t in templates)
            if sig in seen:
                continue
            seen.add(sig)
            iso[r] += 1
            p = subdivided_parents(b, edges, marked)
            box = bracket(p, high[r])
            if box is None:
                continue  # certified no better than an already enclosed rival
            l, h = box
            low[r] = l if low[r] is None else min(low[r], l)
            if high[r] is None or h < high[r]:
                high[r] = h
                witness[r] = (internal, tuple(edges[i] for i in marked), p)

    print(f"b={b} n={n} cores={cores} greedy 2W/n={wbound}"
          f" screens whole degree sequence={wbound*S >= ch}")
    for r in (1, 2, 3):
        assert raw[r] == cores * comb(b-1, r) * comb(b+2, 3-r)
        assert 0 < high[r] - low[r] <= 2
        a, d = low[r]-ch, high[r]-cl
        print(f"  internal={r} triples={raw[r]} nonisomorphic={iso[r]} min_gap=({a},{d})")
        records[r].append((a, d, b, witness[r], c))
        tot_raw[r] += raw[r]
        tot_iso[r] += iso[r]
        if a <= 0:
            internal, marked_edges, p = witness[r]
            print("  CHECK FOR WIN:", internal, marked_edges, first_separator(p, c))

print("Totals by internal count: triples", tot_raw[1:], "nonisomorphic", tot_iso[1:])
for r in (1, 2, 3):
    runs = records[r]
    _, d, b, (internal, marked_edges, p), c = min(runs, key=lambda row: row[1])
    a = min(row[0] for row in runs)
    print(f"GLOBAL internal={r} min_gap=({a},{d})/{S} witness b={b}")
    print("  core edges:", internal, "subdivide:", marked_edges)
    print("  Label the added skeleton leaves starting at b, in ascending core-parent order.")
    print(" ", first_separator(p, c))
```
