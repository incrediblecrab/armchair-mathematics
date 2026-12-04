```python
import itertools as it
import math
from collections import Counter
from fractions import Fraction as F

import networkx as nx
import numpy as np
from scipy.optimize import linprog

cores = [
    "OqMB?KO?G@?A?B?@?AO?B", "OqMB?KO?GP?A?B?@?AO?B",
    "OhcGGc@?GCc@@@O?_?K?@", "OhcGGc@?G?_@?`?C__K@@",
    "OhcGGc@GI?_@?H?___K?H", "OhcGKCO@GA_@O@??c?G@H",
]

def canonical(t):
    t = tuple(t)
    return min(u[i:] + u[:i] for u in (t, t[::-1]) for i in range(len(t)))

def path_orders(G):
    paths = {}
    for b in G:
        if G.degree(b) != 3:
            continue
        for a, c in it.combinations(sorted(G[b]), 2):
            D = (a, b, c)
            if G.degree(a) == G.degree(c) == 3 and not G.has_edge(a, c):
                ext = (set(G[a]) | set(G[b]) | set(G[c])) - set(D)
                if len(ext) == 5:
                    paths[D] = set()

    # Every plane embedding occurs among the orientable rotation systems
    # with |F| = 2 - |V| + |E|. Fix one cubic rotation up to global reversal.
    darts = [(a, b) for a in G for b in G[a]]
    idx = {d:i for i,d in enumerate(darts)}
    rev = [idx[b,a] for a,b in darts]
    base = [0]*len(darts)
    flips = []
    for b in G:
        ns = sorted(G[b])
        flip = []
        for i,a in enumerate(ns):
            base[idx[a,b]] = idx[b,ns[(i+1) % len(ns)]]
            flip.append((idx[a,b], idx[b,ns[(i-1) % len(ns)]]))
        if len(ns) == 3:
            flips.append(flip)
    starts = {D: next(idx[v,u] for u in D for v in G[u] if v not in D) for D in paths}
    embeddings = 0
    for choices in it.product((0,1), repeat=len(flips)-1):
        nxt = base.copy()
        for bit, flip in zip(choices, flips[1:]):
            if bit:
                for i,j in flip:
                    nxt[i] = j
        seen = bytearray(len(darts))
        nf = 0
        for d in range(len(darts)):
            if not seen[d]:
                nf += 1
                while not seen[d]:
                    seen[d] = 1
                    d = nxt[d]
        if nf != 2 - len(G) + G.number_of_edges():
            continue
        embeddings += 1
        for D, start in starts.items():
            t = []
            d = start
            while True:
                d = nxt[d]
                v = darts[d][1]
                if v not in D:
                    t.append(v)
                    d = rev[d]
                if d == start:
                    break
            assert len(set(t)) == len(t) == 5
            paths[D].add(canonical(t))
    assert embeddings and all(paths.values())
    return paths, embeddings

def ints(xs):
    qs = [F(float(x)).limit_denominator(1000000) for x in xs]
    den = math.lcm(*(q.denominator for q in qs))
    return den, [q.numerator*(den//q.denominator) for q in qs]

def incidence(masks, n):
    return ((np.asarray(masks, dtype=np.int64)[None,:] >>
             np.arange(n, dtype=np.int64)[:,None]) & 1).astype(float)

def weight(m, w):
    s = 0
    while m:
        b = m & -m
        s += w[b.bit_length()-1]
        m -= b
    return s

def coverage(supp, n):
    return [sum(x for m,x in supp if m & (1<<i)) for i in range(n)]

def host_data(G, D):
    vs = sorted(set(G)-set(D))
    h = len(vs)
    loc = {v:i for i,v in enumerate(vs)}
    adj = [sum(1<<loc[u] for u in G[v] if u in loc) for v in vs]
    hs = [0]
    for i in range(h):
        hs += [s | (1<<i) for s in hs if not s & adj[i]]
    undom = []
    for s in hs:
        r = (1<<h)-1
        for i in range(h):
            if (s>>i)&1:
                r &= ~((1<<i) | adj[i])
        undom.append(r)
    A = np.vstack([np.ones(len(hs)), incidence(hs,h)])
    return vs, loc, hs, undom, A

C = [j for j in range(32) if not any((j>>i)&(j>>((i+1)%5))&1 for i in range(5))]
legal = [[j for j in C if not j&b] for b in range(32)]
maximal = [[j for j in js if not any(k!=j and (k&j)==j for k in js)] for js in legal]
cost = [2-max(j.bit_count() for j in js) for js in legal]

def test(data, order):
    vs, loc, hs, undom, A = data
    h = len(vs)
    bits = [1<<loc[v] if v is not None else 0 for v in order]
    blocked = [sum(1<<i for i,t in enumerate(bits) if t&s) for s in hs]
    deficits = [cost[b] for b in blocked]
    r = linprog(deficits, A_eq=A, b_eq=[1]+[3/8]*h, method="highs-ds")
    assert r.success, r.message
    den, x = ints(r.x)
    supp = [(s,z) for s,z in zip(hs,x) if z]
    assert min(x)>=0 and sum(x)==den and all(8*k==3*den for k in coverage(supp,h))
    deficit = F(sum(z*c for z,c in zip(x,deficits)),den)
    if deficit:
        dy, y = ints(r.eqlin.marginals)
        assert all(y[0]+weight(s,y[1:]) <= dy*c for s,c in zip(hs,deficits))
        assert F(8*y[0]+3*sum(y[1:]),8*dy) == deficit

    # Maximal compatible pairs suffice for covering: every other pair
    # extends to one. Exact marginals then follow by thinning.
    ng = {j:sum(bits[i] for i in range(5) if (j>>i)&1) for j in C}
    ms = [s | (j<<h) for s,b,u in zip(hs,blocked,undom)
          for j in maximal[b] if not u & ~ng[j]]
    n = h+5
    R = linprog(np.ones(len(ms)), A_ub=-incidence(ms,n),
                b_ub=-np.ones(n), method="highs-ds")
    assert R.success, R.message
    den, x = ints(R.x)
    supp = [(s,k) for s,k in zip(ms,x) if k]
    assert min(x)>=0 and min(coverage(supp,n))>=den
    chi = F(sum(x),den)
    dw, w = ints(-R.ineqlin.marginals)
    assert min(w)>=0 and sum(w)>0
    pent_max = [max(weight(j,w[h:]) for j in js) for js in legal]
    alpha_w = max(weight(s,w[:h])+pent_max[b] for s,b in zip(hs,blocked))
    assert alpha_w == dw and chi == F(sum(w),alpha_w)
    alpha = max(s.bit_count()+2-d for s,d in zip(hs,deficits))
    assert alpha == max(m.bit_count() for m in ms)
    return deficit, chi, alpha, (vs, den, supp, w, alpha_w)

hist = Counter()
examples = {}
for ci, code in enumerate(cores):
    G = nx.from_graph6_bytes(code.encode())
    assert nx.is_connected(G) and max(dict(G.degree()).values()) <= 3
    assert not any(nx.triangles(G).values())
    assert max(map(len,nx.find_cliques(nx.complement(G)))) == 6
    paths, ne = path_orders(G)
    jobs = {}
    for v in G:
        if G.degree(v)==3:
            jobs[v,] = []
            for mid in sorted(G[v]):
                a,b = sorted(set(G[v])-{mid})
                jobs[v,].append((a,mid,b,None,None))
    jobs.update(paths)
    local = Counter()
    for D, orders in jobs.items():
        data = host_data(G,D)
        kind = "vertex" if len(D)==1 else "path"
        for order in sorted(orders):
            deficit, chi, alpha, proof = test(data,order)
            local[kind] += 1
            hist[kind,deficit,chi,alpha] += 1
            key = (deficit,chi,-len(proof[2]),-sum(z for _,z in proof[2]))
            if kind not in examples or key > examples[kind][0]:
                examples[kind] = (key,code,D,order,alpha,proof)
            if chi > F(8,3):
                print("COUNTEREXAMPLE core, deleted, rim terminals, alpha, host order, primal divisor,"
                      " primal mask multiplicities, integer weights, exact alpha_w:",
                      code,D,order,alpha,proof, flush=True)
                raise SystemExit
    print("core",ci,"embeddings up to reflection",ne,"paths",len(paths),
          "labeled replacements modulo rim symmetries",dict(local),flush=True)

for kind in ("vertex","path"):
    for index,name in [(1,"minimum deficit"),(2,"optimal chi_f"),(3,"alpha")]:
        counts = Counter()
        for row,count in hist.items():
            if row[0]==kind:
                counts[row[index]] += count
        print(kind,name,[(str(k),v) for k,v in sorted(counts.items())])
    print("extreme example (rank, core, deleted, rim terminals, alpha, "
          "(host labels, coverage divisor, support mask multiplicities, dual weights, alpha_w)):",
          examples[kind])
```
