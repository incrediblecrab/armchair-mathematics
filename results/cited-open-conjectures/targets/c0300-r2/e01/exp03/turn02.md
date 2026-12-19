```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations
from math import gcd, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

def seed(m, step):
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

def tail(E, u, v):
    a = list(E.neighbors_cw_order(u))
    k = a.index(v)
    return a[k+1:] + a[:k]

def patch(G, E, m, step, v):
    ports = tail(E, 0, v) + tail(E, v, 0)
    assert len(set(ports)) == 4
    vertices = ports + sorted(set(G) - {0, v, *ports})
    idx = {x:i for i,x in enumerate(vertices)}
    H = nx.Graph()
    H.add_nodes_from(range(len(vertices)))
    H.add_edges_from((idx[x],idx[y]) for x,y in G.edges if x in idx and y in idx)
    n = len(H)
    adj = [sum(1 << j for j in H[i]) for i in range(n)]
    assert [H.degree(i) for i in range(n)] == [2]*4 + [3]*(n-4)
    labs = [label(m,step,x) for x in vertices]
    assert all(x.bit_count() == 2 for x in labs)
    assert all(not (labs[i] & labs[j]) for i,j in H.edges)

    groups = [[] for _ in range(16)]
    def enum(rem, s):
        if not rem:
            groups[s & 15].append(s)
            return
        b = rem & -rem
        enum(rem ^ b, s)
        enum((rem ^ b) & ~adj[b.bit_length()-1], s | b)
    enum((1 << n)-1, 0)
    sets = [s for group in groups for s in group
            if all((s >> i) & 1 or s & adj[i] for i in range(4,n))]
    return H, vertices, labs, groups, sets

patches = {}
for m,step,reps in [(4,1,[("C",4)]), (5,1,[("5R",1),("5S",5)]),
                    (7,1,[("7R",1),("7S",7)]), (10,2,[("D",10)])]:
    G = seed(m,step)
    ok,E = nx.check_planarity(G)
    assert ok
    autos = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    covered = set()
    for name,v in reps:
        orbit = {tuple(sorted((a[0],a[v]))) for a in autos}
        assert not covered.intersection(orbit)
        covered.update(orbit)
        H,V,lab,groups,sets = patches[name] = patch(G,E,m,step,v)
        print(name, "deleted", (0,v), "orbit", len(orbit), "port-first order", V,
              "local sets", sum(map(len,groups)), "retained", len(sets))
    assert len(covered) == G.number_of_edges()

relabels = [{x:sum(1 << p[i] for i in range(5) if x >> i & 1)
             for x in range(32)} for p in permutations(range(5))]

def maxima(groups, weights):
    return [max((sum(w for j,w in enumerate(weights) if s >> j & 1)
                 for s in group), default=-1) for group in groups]

def solve(x,y,match):
    H,_,la,ga,A = patches[x]
    K,_,lb,gb,B = patches[y]
    n,m = len(H),len(K)

    # Keep the port-first indices; disjoint_union can renumber by iteration order.
    J = H.copy()
    J.add_nodes_from(range(n,n+m))
    J.add_edges_from((n+i,n+j) for i,j in K.edges)
    J.add_edges_from((i,n+j) for i,j in enumerate(match))
    assert nx.check_planarity(J)[0], (x,y,match,"nonplanar")
    assert all(d == 3 for _,d in J.degree()), (x,y,match,list(J.degree()))
    assert not any(nx.triangles(J).values())

    shortcut = any(all(not (la[i] & p[lb[j]]) for i,j in enumerate(match))
                   for p in relabels)
    back = [sum(((b >> j) & 1) << i for i,j in enumerate(match)) for b in range(16)]
    pairs = [(a,b) for a in range(16) if ga[a] for b in range(16)
             if gb[b] and not (a & back[b])]
    sa = [max(map(int.bit_count,g),default=-1) for g in ga]
    sb = [max(map(int.bit_count,g),default=-1) for g in gb]
    alpha = max(sa[a]+sb[b] for a,b in pairs)

    k,z = len(A),len(A)+len(B)
    last = z+len(pairs)
    eq = np.zeros((33,last+1),dtype=np.int8)
    ub = np.zeros((n+m,last+1),dtype=np.int8)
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
    assert result.success, (x,y,match,result.message)

    nz = [int(i) for i in np.flatnonzero(result.x[:last] > 0)]
    for limit in (10000, 1000000, 100000000):
        xs = [F(float(result.x[i])).limit_denominator(limit) for i in nz]
        den = lcm(*(f.denominator for f in xs))
        mass = {i:int(f*den) for i,f in zip(nz,xs) if f}
        balance = [0]*33
        cover = [0]*(n+m)
        left,right,coupling = [],[],[]
        for i,w in mass.items():
            assert w > 0
            if i < z:
                s,off,row,nv = (A[i],0,0,n) if i < k else (B[i-k],n,16,m)
                (left if i < k else right).append((s,w))
                balance[row+(s & 15)] += w
                for j in range(nv):
                    cover[off+j] += w*((s >> j) & 1)
            else:
                a,b = pairs[i-z]
                coupling.append((a,b,w))
                balance[a] -= w
                balance[16+b] -= w
                balance[32] += w
        if balance != rhs[:-1]+[den]:
            continue
        lower = F(min(cover),den)

        ys = [F(max(0.,-float(u))).limit_denominator(limit)
              for u in result.ineqlin.marginals]
        scale = lcm(*(f.denominator for f in ys))
        w = [int(f*scale) for f in ys]
        g = gcd(*w)
        if not g:
            continue
        w = [u//g for u in w]
        ma,mb = maxima(ga,w[:n]),maxima(gb,w[n:])
        M = max(ma[a]+mb[b] for a,b in pairs)
        if lower == F(M,sum(w)):
            cert = dict(den=den,left=left,right=right,coupling=coupling,
                        weights=w,M=M,total=sum(w))
            if 8*M < 3*sum(w):
                print("SEPARATOR",x,y,match,"certificate",cert,
                      "mask maxima",ma,mb,flush=True)
            return lower,shortcut,F(alpha,n+m),cert
    raise ArithmeticError(("unverified optimum",x,y,match,result.fun))

hist, independence = Counter(), Counter()
shortcuts = 0
best = None
for x,y in combinations_with_replacement(patches,2):
    vals = Counter()
    direct = 0
    for sign in (1,-1):
        for shift in range(4):
            match = tuple((shift+sign*i) % 4 for i in range(4))
            t,s,a,cert = solve(x,y,match)
            vals[t] += 1
            independence[a] += 1
            direct += s
            key = (t,s,cert["den"],len(cert["weights"]))
            if best is None or key < best[0]:
                best = (key,x,y,match,cert)
    hist.update(vals)
    shortcuts += direct
    print(x,y,"permutation certificates",direct,
          "optimal marginals",{str(t):v for t,v in sorted(vals.items())},flush=True)
assert sum(hist.values()) == 168
print("TOTAL",sum(hist.values()),"permutation certificates",shortcuts,
      "exact optimal marginals",{str(t):v for t,v in sorted(hist.items())},
      "minimum alpha/n",min(independence))
print("MINIMUM EXAMPLE",best[1:])
```
