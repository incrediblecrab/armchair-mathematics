```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations
from math import gcd, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

def make_seed(m, step):
    G = nx.Graph()
    for i in range(m):
        G.add_edges_from([(i, (i+1) % m), (i, m+i),
                          (m+i, m+(i+step) % m)])
    return G

def label(m, step, v):
    layer, i = divmod(v, m)
    if step == 2:
        offsets = (3, 4) if layer else (0, 2)
        return sum(1 << ((i+d) % 5) for d in offsets)
    if m == 4:
        return (3, 12)[(i+layer) % 2]
    j = ((i+layer) % m) % 5
    return (1 << j) | (1 << ((j+2) % 5))

def cyclic_tail(E, u, v):
    a = list(E.neighbors_cw_order(u))
    k = a.index(v)
    return a[k+1:] + a[:k]

def patch(G, E, m, step, u, v):
    ports = cyclic_tail(E, u, v) + cyclic_tail(E, v, u)
    assert len(set(ports)) == 4
    vertices = ports + sorted(set(G) - {u, v, *ports})
    H = nx.relabel_nodes(G.subgraph(vertices), {x:i for i,x in enumerate(vertices)})
    n = len(H)
    adj = [sum(1 << j for j in H[i]) for i in range(n)]
    labs = [label(m, step, x) for x in vertices]
    assert all(x.bit_count() == 2 for x in labs)
    assert all(not (labs[i] & labs[j]) for i,j in H.edges)

    groups = [[] for _ in range(16)]
    def enum(available, chosen):
        if not available:
            groups[chosen & 15].append(chosen)
            return
        b = available & -available
        rest = available ^ b
        enum(rest, chosen)
        enum(rest & ~adj[b.bit_length()-1], chosen | b)
    enum((1 << n)-1, 0)
    # Extending a set by a nonport does not affect its coupling constraints.
    sets = [s for group in groups for s in group
            if all((s >> i) & 1 or s & adj[i] for i in range(4, n))]
    return H, ports, labs, groups, sets

patches = {}
for m, step, reps in [(4,1,[("C",4)]), (5,1,[("5R",1),("5S",5)]),
                      (7,1,[("7R",1),("7S",7)]), (10,2,[("D",10)])]:
    G = make_seed(m, step)
    ok, E = nx.check_planarity(G)
    assert ok
    autos = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    covered = set()
    for name,v in reps:
        orbit = {tuple(sorted((a[0], a[v]))) for a in autos}
        assert not covered.intersection(orbit)
        covered.update(orbit)
        P = patches[name] = patch(G,E,m,step,0,v)
        print(name, "deleted", (0,v), "orbit", len(orbit), "ports", P[1],
              "local sets", sum(map(len,P[3])), "retained", len(P[4]))
    assert len(covered) == G.number_of_edges()

relabels = [{x:sum(1 << p[i] for i in range(5) if x >> i & 1)
             for x in range(32)} for p in permutations(range(5))]

def permuted_mask(b, match):
    return sum(((b >> j) & 1) << i for i,j in enumerate(match))

def solve(P,Q,match):
    H, _, la, ga, A = P
    K, _, lb, gb, B = Q
    n,m = len(H),len(K)
    J = nx.disjoint_union(nx.convert_node_labels_to_integers(H, ordering="sorted"),
                          nx.convert_node_labels_to_integers(K, ordering="sorted"))
    J.add_edges_from((i,n+j) for i,j in enumerate(match))
    assert nx.is_planar(J) and all(d == 3 for _,d in J.degree())
    assert not any(nx.triangles(J).values())

    shortcut = any(all(not (la[i] & p[lb[j]]) for i,j in enumerate(match))
                   for p in relabels)
    pairs = [(a,b) for a in range(16) if ga[a] for b in range(16)
             if gb[b] and not (a & permuted_mask(b,match))]
    alpha = max(max(s.bit_count() for s in ga[a]) + max(s.bit_count() for s in gb[b])
                for a,b in pairs)

    k,h = len(A),len(B)
    z = k+h
    last = z+len(pairs)
    eq = np.zeros((33,last+1), dtype=np.int8)
    ub = np.zeros((n+m,last+1), dtype=np.int8)
    for sets,start,row,off,nv in [(A,0,0,0,n),(B,k,16,n,m)]:
        for i,s in enumerate(sets,start):
            eq[row+(s & 15),i] = 1
            ub[off:off+nv,i] = [-((s >> j) & 1) for j in range(nv)]
    for i,(a,b) in enumerate(pairs,z):
        eq[a,i] = eq[16+b,i] = -1
        eq[32,i] = 1
    ub[:,last] = 1
    c = np.zeros(last+1)
    c[last] = -1
    rhs = [0]*32+[1]
    result = linprog(c,A_eq=csr_matrix(eq),b_eq=rhs,A_ub=csr_matrix(ub),
                     b_ub=np.zeros(n+m),bounds=(0,None),method="highs-ds")
    assert result.success, result.message

    # Floating point only locates witnesses. Accept neither bound without
    # verifying it against the independent sets with integer arithmetic.
    nz = np.flatnonzero(result.x > 0)
    for limit in (10000, 1000000, 100000000):
        xs = [F(float(result.x[i])).limit_denominator(limit) for i in nz]
        den = lcm(*(x.denominator for x in xs))
        mass = {i:int(x*den) for i,x in zip(nz,xs) if x}
        balance = [0]*33
        cover = [0]*(n+m)
        for i,w in mass.items():
            if i < z:
                s,off,row,nv = (A[i],0,0,n) if i < k else (B[i-k],n,16,m)
                balance[row+(s & 15)] += w
                for j in range(nv):
                    cover[off+j] += w*((s >> j) & 1)
            elif i < last:
                a,b = pairs[i-z]
                balance[a] -= w
                balance[16+b] -= w
                balance[32] += w
        if balance != [0]*32+[den]:
            continue
        lower = F(min(cover),den)
        ys = [F(max(0.,-float(y))).limit_denominator(limit)
              for y in result.ineqlin.marginals]
        scale = lcm(*(y.denominator for y in ys))
        w = [int(y*scale) for y in ys]
        if not sum(w):
            continue
        g = gcd(*w)
        w = [u//g for u in w]
        def maxima(groups, weights):
            return [max((sum(u for j,u in enumerate(weights) if s >> j & 1)
                         for s in group), default=-1) for group in groups]
        ma,mb = maxima(ga,w[:n]),maxima(gb,w[n:])
        M = max(ma[a]+mb[b] for a,b in pairs)
        upper = F(M,sum(w))
        if lower == upper:
            if 8*M < 3*sum(w):
                print("SEPARATOR",match,"weights (ports first)",w,
                      "mask maxima",ma,mb,"M",M,"total",sum(w),flush=True)
            return lower, shortcut, F(alpha,n+m)
    raise ArithmeticError(("could not reconstruct exact optimum",match,result.fun))

hist, independence = Counter(), Counter()
shortcuts = 0
for x,y in combinations_with_replacement(patches,2):
    vals = Counter()
    direct = 0
    for sign in (1,-1):
        for shift in range(4):
            match = tuple((shift+sign*i) % 4 for i in range(4))
            t,s,a = solve(patches[x],patches[y],match)
            vals[t] += 1
            independence[a] += 1
            direct += s
            if t < F(3,8):
                print("COUNTEREXAMPLE",x,y,match,"optimum",t,flush=True)
    hist.update(vals)
    shortcuts += direct
    print(x,y,"permutation certificates",direct,
          "optimal marginals",{str(t):v for t,v in sorted(vals.items())},flush=True)
print("TOTAL",sum(hist.values()),"permutation certificates",shortcuts,
      "exact optimal marginals",{str(t):v for t,v in sorted(hist.items())},
      "minimum alpha/n",min(independence))
```
