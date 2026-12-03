```python
from collections import Counter
from fractions import Fraction as F
from itertools import product, accumulate
from math import lcm, gcd
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Rule (L,k): the endpoint incident with a_i also takes incidence k,
# where 1 = c_{i-1}, 2 = b_{i+1}, 3 = c_{i+1}. Rules are (odd,even).
rules = list(product((1, 2), (1, 2, 3)))

def strip(m, pair=None):
    spec = [pair[i % 2] if pair and 1 <= i <= m-3 else (0, 0)
            for i in range(m)]  # i is zero-based here
    widths = [3 + L for L, k in spec[:-1]] + [2]
    def port(i, p):
        L, k = spec[i]
        return 2 if p in (0, k) else 2 + L
    G = nx.Graph()
    for i, width in enumerate(widths):
        G.add_nodes_from((i, j) for j in range(width))
        G.add_edge((i, 0), (i, 1))
        if i < m-1:
            G.add_edge((i, 0), (i, 2))
            for j in range(2, width-1):
                G.add_edge((i, j), (i, j+1))
            G.add_edge((i, 1), (i+1, 0))
            G.add_edge((i, port(i, 2)), (i+1, 1))
        if i < m-2:
            G.add_edge((i, port(i, 3)), (i+1, port(i+1, 1)))
    return G, widths

def network(G, widths):
    # A state before cell i is the mask forbidden by the previous cell.
    # An arc chooses the entire independent mask in i, including the empty mask.
    offset = [0] + list(accumulate(widths))
    current = {0: 0}
    nn = 1
    arcs = []
    for i, width in enumerate(widths):
        options = []
        for mask in range(1 << width):
            js = [j for j in range(width) if mask >> j & 1]
            if any(G.has_edge((i,j), (i,k)) for j in js for k in js if j < k):
                continue
            ban = 0
            for j in js:
                for t,k in G[i,j]:
                    if t == i+1:
                        ban |= 1 << k
            options.append((mask, ban, tuple(offset[i]+j for j in js)))
        nxt = {}
        for oldban, u in current.items():
            for mask, ban, hits in options:
                if mask & oldban:
                    continue
                if ban not in nxt:
                    nxt[ban] = nn
                    nn += 1
                arcs.append((u, nxt[ban], hits))
        current = nxt
    assert current == {0: nn-1}
    return nn, arcs

def mwis(nn, arcs, weights):
    best = [None]*nn
    best[0] = 0
    for u,v,hits in arcs:
        z = best[u] + sum(weights[j] for j in hits)
        if best[v] is None or z > best[v]:
            best[v] = z
    return best[-1]

def integers(vals, bound):
    qs = [F(float(x)).limit_denominator(bound) for x in vals]
    den = lcm(*(x.denominator for x in qs))
    return den, [x.numerator * (den//x.denominator) for x in qs]

def paths(nn, arcs, flow):
    flow = flow.copy()
    adj = [[] for _ in range(nn)]
    for e,(u,v,hits) in enumerate(arcs):
        if flow[e]:
            adj[u].append(e)
    out = []
    while any(flow[e] for e in adj[0]):
        u, mask, path = 0, 0, []
        while u != nn-1:
            e = next(e for e in adj[u] if flow[e])
            path.append(e)
            _,u,hits = arcs[e]
            for j in hits:
                mask |= 1 << j
        mass = min(flow[e] for e in path)
        for e in path:
            flow[e] -= mass
        out.append((mass, hex(mask)))
    assert not any(flow)
    return out

def solve(n, nn, arcs):
    E = len(arcs)
    er, ec, ev, cr, cc, cv = [], [], [], [], [], []
    for e,(u,v,hits) in enumerate(arcs):
        er.append(u); ec.append(e); ev.append(1)
        if v != nn-1:
            er.append(v); ec.append(e); ev.append(-1)
        for j in hits:
            cr.append(j); cc.append(e); cv.append(-1)
    for j in range(n):
        cr.append(j); cc.append(E); cv.append(1)
    eq = coo_matrix((ev,(er,ec)), shape=(nn-1,E+1)).tocsr()
    ub = coo_matrix((cv,(cr,cc)), shape=(n,E+1)).tocsr()
    b = np.zeros(nn-1); b[0] = 1
    for method in ('highs-ds','highs-ipm'):
        r = linprog(np.r_[np.zeros(E), -1.], A_ub=ub, b_ub=np.zeros(n),
                    A_eq=eq, b_eq=b, bounds=(0,None), method=method)
        if not r.success:
            raise RuntimeError(r.message)
        for bound in (100, 10000, 1000000, 100000000):
            _, w = integers(-r.ineqlin.marginals, bound)
            if min(w) < 0 or not sum(w):
                continue
            g = gcd(*w)
            w = [v//g for v in w]
            A = mwis(nn, arcs, w)
            upper = F(A, sum(w))
            den, flow = integers(r.x[:-1], bound)
            if min(flow) < 0:
                continue
            balance, cover = [0]*nn, [0]*n
            for f,(u,v,hits) in zip(flow, arcs):
                if f:
                    balance[u] += f; balance[v] -= f
                    for j in hits:
                        cover[j] += f
            if (balance == [den]+[0]*(nn-2)+[-den]
                and F(min(cover),den) == upper):
                law = paths(nn, arcs, flow)
                assert sum(h for h,s in law) == den
                return upper, w, A, den, law
    raise ArithmeticError("could not reconstruct matching exact certificates")

for m in (9,12):
    G0, widths = strip(m)
    nn, arcs = network(G0, widths)
    a0 = mwis(nn, arcs, [1]*len(G0))
    assert a0 == m and len(G0) == 3*m-1
    assert nx.check_planarity(G0)[0] and not any(nx.triangles(G0).values())
    assert sum(d == 4 for _,d in G0.degree()) == m-3
    print("control m,n,alpha,D:", m,len(G0),a0,3*len(G0)-8*a0, flush=True)
    table, examples, units = {}, [], []
    for odd,even in product(rules, repeat=2):
        G,widths = strip(m, (odd,even))
        assert max(dict(G.degree()).values()) <= 3
        assert not any(nx.triangles(G).values())
        planar, embedding = nx.check_planarity(G)
        if not planar:
            table[odd,even] = 'NP'
            continue
        embedding.check_structure()
        nn,arcs = network(G,widths)
        alpha = mwis(nn,arcs,[1]*len(G))
        units.append(3*len(G)-8*alpha)
        expected = 3*m-1 + sum((odd,even)[i%2][0] for i in range(1,m-2))
        assert len(G) == expected
        try:
            p,w,A,den,law = solve(len(G),nn,arcs)
        except ArithmeticError as e:
            table[odd,even] = '?'
            print("uncertified:",m,odd,even,str(e),flush=True)
            continue
        table[odd,even] = str(p)
        examples.append((p,len(law),sum(w),odd,even,len(G),alpha,w,A,den,law))
        if 8*A < 3*sum(w):
            print("VIOLATION m,odd,even,widths,w,W,A,D:",
                  m,odd,even,widths,w,sum(w),A,3*sum(w)-8*A,flush=True)
    print("rules in row/column order:",rules)
    for odd in rules:
        print(odd, " ".join(table[odd,even] for even in rules))
    print("counts:",dict(Counter(table.values())),"unit D range:",min(units),max(units))
    if examples:
        p,_,W,odd,even,n,alpha,w,A,den,law = min(examples)
        print("worst example m,odd,even,n,alpha,p,W,A:",m,odd,even,n,alpha,p,W,A)
        print("w:",w)
        print("optimal law (mass numerator, independent-set hex mask), denominator",den,":",law)
    print(flush=True)
```
