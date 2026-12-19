```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, lcm
from time import monotonic

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

seed = (0, 1, 3, 0, 2)
strings = [seed] + [r for s in product(range(5), repeat=4) if (r := (0,) + s) != seed]
pent = [m for m in range(32) if not (m & ((m >> 1) | ((m & 1) << 4)))]
assert len(pent) == 11
sink = 193

@cache
def bits(m):
    return tuple(i for i in range(m.bit_length()) if (m >> i) & 1)

@cache
def moves(m, r):
    p = ((m >> r) | (m << (5-r))) & 31
    out = []
    for t in range(64):
        if t & (t >> 1):
            continue
        if any((p >> i) & (t >> j) & 1 for i, j in [(4,0),(0,1),(1,3),(2,5)]):
            continue
        k = ((p >> 3) & 1) | ((t & 1) << 1) | (t & 4) | ((t & 48) >> 1)
        out.append((k, t))
    return out

def build(r):
    E = [(i, (i+1) % 5) for i in range(5)]
    P = list(range(5))
    arcs = [(0, 1+m, m) for m in pent]
    live = set(pent)
    for j, s in enumerate(r):
        P = P[s:] + P[:s]
        a,b,c,d,e,f = range(5+6*j, 11+6*j)
        E.extend([(P[4],a),(a,b),(b,P[0]),(b,c),(c,d),(d,P[1]),(d,e),(e,f),(f,P[2])])
        P = [P[3],a,c,e,f]
        nxt = set()
        for m in sorted(live):
            for k,t in moves(m,s):
                arcs.append((1+32*j+m, 33+32*j+k, t << a))
                nxt.add(k)
        live = nxt
    E.extend((35+i, 35+(i+1)%5) for i in range(5))
    E.extend((P[i],35+i) for i in range(5))
    for m in sorted(live):
        arcs.extend((161+m,sink,k << 35) for k in pent if not m & k)
    return E, arcs

def transfer(arcs, w):
    val = {m: sum(w[i] for i in bits(m)) for _,_,m in arcs}
    f = [-1]*(sink+1)
    f[0] = 0
    for u,v,m in arcs:
        if f[u] >= 0:
            f[v] = max(f[v], f[u] + val[m])
    return f, val

def maximum_arcs(arcs, f, val):
    h = [-1]*(sink+1)
    h[sink] = 0
    for u,v,m in reversed(arcs):
        if h[v] >= 0:
            h[u] = max(h[u], h[v] + val[m])
    return [(u,v,m) for u,v,m in arcs
            if f[u] >= 0 and h[v] >= 0 and f[u]+val[m]+h[v] == f[sink]]

# Epigraph of the normalized weighted LP: for each allowed transfer,
# potential[v] >= potential[u] + weight(new vertices); potential[source] = 0.
# Its arc multipliers give a unit flow, hence a distribution on independent sets.
def normalized_lp(arcs):
    rows, cols, data = [], [], []
    for j,(u,v,m) in enumerate(arcs):
        ci = list(bits(m))
        if u:
            ci.append(39+u)
        rows.extend([j]*(len(ci)+1))
        cols.extend(ci+[39+v])
        data.extend([1]*len(ci)+[-1])
    nvar = 40+sink
    mat = coo_matrix((data,(rows,cols)),shape=(len(arcs),nvar)).tocsr()
    obj = np.zeros(nvar)
    obj[-1] = 1
    eq = np.zeros((1,nvar))
    eq[0,:40] = 1
    res = linprog(obj, A_ub=mat, b_ub=np.zeros(len(arcs)), A_eq=eq, b_eq=[1],
                  bounds=[(0,None)]*40 + [(None,None)]*sink, method="highs-ds",
                  options={"primal_feasibility_tolerance":1e-9,
                           "dual_feasibility_tolerance":1e-9})
    if not res.success:
        raise ArithmeticError(res.message)
    return res.x[:40], -res.ineqlin.marginals

def integers(x, limit):
    fr = [Fraction(float(t)).limit_denominator(limit) for t in x]
    D = lcm(*(q.denominator for q in fr))
    return D, [q.numerator*(D//q.denominator) for q in fr]

def certify(full, used, E, restricted):
    x, y = normalized_lp(used)
    pos = np.flatnonzero(y > 0)
    for lim in [10000, 1000000, 100000000]:
        _, w = integers(x,lim)
        if restricted:
            w = [1]*40
        if min(w) < 0 or not sum(w):
            continue
        g = gcd(*w)
        w = [z//g for z in w]
        A = transfer(full,w)[0][sink]
        W = sum(w)
        D, flow = integers(y[pos],lim)
        balance = [0]*(sink+1)
        cover = [0]*40
        adj = defaultdict(list)
        for j,z in zip(pos,flow):
            if not z:
                continue
            u,v,m = used[j]
            balance[u] -= z
            balance[v] += z
            for i in bits(m):
                cover[i] += z
            adj[u].append([v,m,z])
        if balance != [-D]+[0]*(sink-1)+[D] or min(cover)*W < A*D:
            continue
        # Independently check the decomposed sets against the actual edge list.
        law = Counter()
        while adj[0]:
            u, mask, path = 0, 0, []
            while u != sink:
                v,m,z = adj[u][-1]
                assert not (mask & m)
                mask |= m
                path.append(u)
                u = v
            mass = min(adj[u][-1][2] for u in path)
            for u in path:
                adj[u][-1][2] -= mass
                if adj[u][-1][2] == 0:
                    adj[u].pop()
            law[mask] += mass
        assert sum(law.values()) == D
        assert all(not any((m >> u) & (m >> v) & 1 for u,v in E) for m in law)
        assert [sum(z for m,z in law.items() if m >> i & 1) for i in range(40)] == cover
        return Fraction(W,A), w, A, D, sorted(law.items())
    return None

start = monotonic()
alphas, alpha_counts = {}, Counter()
for r in strings:
    E, arcs = build(r)
    G = nx.Graph(E)
    assert len(G) == 40 and len(E) == G.number_of_edges() == 60
    assert set(dict(G.degree()).values()) == {3}
    assert not any(nx.triangles(G).values()) and nx.check_planarity(G)[0]
    f, val = transfer(arcs,[1]*40)
    alphas[r] = f[sink]
    alpha_counts[f[sink]] += 1
    if r == seed:
        branches = {k:max(f[u]+k.bit_count() for u,v,m in arcs if v==sink and m==k<<35)
                    for k in pent}
        print("seed cap mask -> unit optimum:", branches, flush=True)
print("eligible presentations:",len(strings),"alpha histogram:",dict(sorted(alpha_counts.items())),flush=True)

hist, misses, examples = Counter(), [], {}
for idx,r in enumerate(strings):
    if monotonic()-start > 268:
        print("time cutoff at index",idx,flush=True)
        break
    E, full = build(r)
    sol = None
    if alphas[r] == 15:
        f,val = transfer(full,[1]*40)
        sol = certify(full,maximum_arcs(full,f,val),E,True)
    if sol is None:
        sol = certify(full,full,E,False)
    if sol is None:
        misses.append(r)
        continue
    q,w,A,D,law = sol
    hist[(alphas[r],q)] += 1
    examples.setdefault(q,r)
    if r == seed:
        print("seed chi_f, weights, W, A:",str(q),w,sum(w),A,flush=True)
        print("seed law denominator and (independent-set mask,numerator):",D,law,flush=True)
    if 3*sum(w) > 8*A:
        print("COUNTEREXAMPLE:",r,"weights",w,"W",sum(w),"A",A,flush=True)
        break
else:
    print("finished all rotation strings",flush=True)
print("exact (alpha,chi_f,count):",[(a,str(q),v) for (a,q),v in sorted(hist.items())])
print("representative rotations by chi_f:",[(str(q),examples[q]) for q in sorted(examples)])
print("uncertified:",misses,"elapsed:",round(monotonic()-start,1))
```
