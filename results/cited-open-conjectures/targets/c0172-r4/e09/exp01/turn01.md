```python
import itertools as it
import shutil
from pathlib import Path
from functools import reduce
from operator import or_
import networkx as nx
from pysat.solvers import Solver

print("tools", {s: shutil.which(s) for s in
                ("plantri", "plantri-full", "labelg", "g++", "clang++")})
print("local graph resources", sorted(str(p) for p in Path.cwd().iterdir()
      if p.name.startswith("plantri") or p.suffix in (".g6", ".pc", ".s6", ".gz"))[:100])

def OR(xs):
    return reduce(or_, xs, 0)

def direct_zero(adj):
    # Independent encoding: two bits per color. A neighborhood has >=3
    # colors iff neither bit nor their XOR is constant on it.
    n = len(adj)
    with Solver(name="g4") as s:
        for i in range(n):
            a,b,t = 3*i+1,3*i+2,3*i+3
            for x,y,z in it.product(range(2), repeat=3):
                if z != (x ^ y):
                    s.add_clause([(-v if bit else v) for v,bit in zip((a,b,t),(x,y,z))])
        for ns in adj:
            if len(ns) >= 3:
                for j in (1,2,3):
                    row = [3*w+j for w in ns]
                    s.add_clause(row)
                    s.add_clause([-x for x in row])
            elif len(ns) == 2:
                a,b = ns
                for x,y in it.product(range(2), repeat=2):
                    s.add_clause([(-v if bit else v) for v,bit in
                                  ((3*a+1,x),(3*b+1,y),(3*a+2,x),(3*b+2,y))])
        return not s.solve()

def audit(parent, deleted):
    labels = sorted(set(parent) - {deleted})
    n = len(labels)
    g = nx.convert_node_labels_to_integers(parent.subgraph(labels), ordering="sorted")
    adj = [tuple(sorted(g[v])) for v in range(n)]
    # In a 4-connected sphere triangulation every 3-cycle is facial.
    faces = [(a,b,c) for a,b in g.edges for c in set(g[a]) & set(g[b])
             if a < b < c]
    assert len(faces) == 2*len(parent)-4-parent.degree(deleted)
    C = range(4)
    def defects(c):
        return tuple(v for v,ns in enumerate(adj)
                     if len({c[w] for w in ns}) < min(3,len(ns)))
    def mask(vs):
        return OR(1 << v for v in vs)

    # Bit position U is one labeled assignment of all untouched indicators.
    # Impose both directions of both fixed-point conditions.
    allbits = (1 << (1 << n))-1
    us = [(allbits // ((1 << (1 << v))+1)) << (1 << v) for v in range(n)]
    ms = [allbits ^ OR(us[v] for v in f) for f in faces]
    fixed = allbits
    for v in range(n):
        fixed &= us[v] ^ OR(ms[i] for i,f in enumerate(faces) if v in f)

    # Enumerate proper colors exactly, pinning one ordered triangle to 012.
    order = list(faces[0])
    while len(order) < n:
        order.append(max(set(range(n))-set(order),
                         key=lambda v: (len(set(adj[v]) & set(order)),len(adj[v]),-v)))
    c = [-1]*n
    for k,v in enumerate(order[:3]):
        c[v] = k
    ds = set()
    def proper(i):
        if i == n:
            ds.add(mask(defects(c)))
            return 1
        v = order[i]
        allowed = set(C)-{c[w] for w in adj[v]}
        total = 0
        for k in allowed:
            c[v] = k
            total += proper(i+1)
        c[v] = -1
        return total
    proper_count = proper(3)
    minimal = []
    remaining = fixed
    for d in sorted(ds, key=lambda x:(x.bit_count(),x)):
        if not any((d & e) == e for e in minimal):
            minimal.append(d)
            remaining &= OR(us[v] for v in range(n) if d >> v & 1)
    seeded = remaining.bit_count()

    # Incremental exact core solver; only marked faces and actual untouched
    # vertices are activated. No global edge-properness constraints.
    def X(v,k):
        return 4*v+k+1
    U = [4*n+v+1 for v in range(n)]
    M = [5*n+i+1 for i in range(len(faces))]
    rounds = 0
    with Solver(name="g4") as s:
        for v in range(n):
            row = [X(v,k) for k in C]
            s.add_clause(row)
            for x,y in it.combinations(row,2):
                s.add_clause([-x,-y])
        s.add_clause([X(0,0)])
        for i,f in enumerate(faces):
            for v,w in it.combinations(f,2):
                for k in C:
                    s.add_clause([-M[i],-X(v,k),-X(w,k)])
        for v,ns in enumerate(adj):
            if ns:
                for small in it.combinations(C,min(3,len(ns))-1):
                    s.add_clause([-U[v]]+[X(w,k) for w in ns for k in C if k not in small])
        while remaining:
            u = (remaining & -remaining).bit_length()-1
            un = [v for v in range(n) if u >> v & 1]
            marks = [i for i,f in enumerate(faces) if not (mask(f) & u)]
            full = [set(ns) for ns in adj]
            for i in marks:
                t = len(full)
                full.append(set(faces[i]))
                for v in faces[i]:
                    full[v].add(t)
            assert set(un) == set(range(n))-set().union(*(set(faces[i]) for i in marks))
            if not s.solve(assumptions=[U[v] for v in un]+[M[i] for i in marks]):
                assert direct_zero(full)
                print("ZERO", nx.to_graph6_bytes(parent,header=False).strip(),
                      "deleted",deleted,"U",[labels[v] for v in un],
                      "marked",[tuple(labels[v] for v in faces[i]) for i in marks])
                raise SystemExit
            model = set(s.get_model())
            c = [next(k for k in C if X(v,k) in model) for v in range(n)]
            ext = c+[next(iter(set(C)-{c[v] for v in faces[i]})) for i in marks]
            assert all(len({ext[w] for w in ns}) >= min(3,len(ns)) for ns in full)
            R = [i for i,f in enumerate(faces) if len({c[v] for v in f}) != 3]
            clause = OR(ms[i] for i in R) | OR(us[v] for v in defects(c))
            assert not (clause >> u & 1)
            remaining &= clause
            rounds += 1
    print(dict(deleted=deleted, fixed_U=fixed.bit_count(), proper_pinned=proper_count,
               minimal_D=len(minimal), U_without_proper_witness=seeded,
               nonproper_witness_clauses=rounds, unresolved=remaining.bit_count()))

# Order-16 pilot: the 14-gonal bipyramid has exactly two deletion orbits.
# Exhaust the entire fixed-point domain, so neither interpretation nor
# validity of a skipped-set filter is needed for these two complements.
P = nx.cycle_graph(14)
P.add_edges_from((h,v) for h in (14,15) for v in range(14))
assert nx.check_planarity(P)[0] and nx.node_connectivity(P) == 4
for d in (14,0):
    audit(P,d)
```
