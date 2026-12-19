```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

data = [
    ("07 08 16 19 23 25 34 48 49 57 59 67 68", (0,2,3)),
    ("01 09 18 23 27 36 45 48 49 56 57 69 78", (0,1,2)),
    ("06 09 17 18 23 29 35 47 48 49 56 58 67", (0,2,3)),
    ("07 09 16 18 23 29 35 45 48 49 56 67 78", (0,2,3)),
    ("08 09 13 17 23 26 47 48 49 56 57 59 68", (1,2,3)),
    ("08 09 13 17 23 26 47 48 49 56 58 59 67", (1,2,3)),
    ("08 09 16 17 23 29 35 46 47 48 57 58 69", (0,2,3)),
    ("08 09 16 17 23 29 35 47 48 49 56 57 68", (0,2,3)),
    ("08 09 16 17 23 29 38 46 47 49 56 57 58", (0,2,3)),
    ("08 09 17 18 26 29 35 37 45 46 49 58 67", (0,1,2)),
    ("08 09 17 19 23 26 35 45 46 48 59 67 78", (1,2,3)),
    ("08 09 17 19 23 26 35 46 48 49 56 57 78", (1,2,3)),
]
patches = []
for text, terminals in data:
    edges = [tuple(map(int, e)) for e in text.split()]
    adj = [0]*10
    for v,w in edges:
        adj[v] |= 1 << w
        adj[w] |= 1 << v
    sets = [0]
    for v in range(10):
        sets += [s | (1 << v) for s in sets if not (s & adj[v])]
    patches.append((edges, terminals, sets))

def mask(s, ts):
    return sum(((s >> v) & 1) << k for k,v in enumerate(ts))

def integerize(values):
    z = [F(float(x)).limit_denominator(10**6) for x in values]
    d = lcm(*(x.denominator for x in z))
    return [int(x*d) for x in z], d

compatible = [(a,b) for a in range(8) for b in range(8) if not (a & b)]
assert len(compatible) == 27
target = F(3,8)

def solve(i,j,perm):
    le, lt, ls = patches[i]
    re, rt, rs = patches[j]
    rt = tuple(rt[k] for k in perm)
    g = nx.Graph()
    g.add_nodes_from(range(20))
    g.add_edges_from(le)
    g.add_edges_from((10+v,10+w) for v,w in re)
    g.add_edges_from((v,10+w) for v,w in zip(lt,rt))
    assert nx.is_connected(g) and max(dict(g.degree()).values()) <= 3
    assert not any(nx.triangles(g).values())
    if not nx.check_planarity(g)[0]:
        return None

    lm = [mask(s,lt) for s in ls]
    rm = [mask(s,rt) for s in rs]
    n, m = len(ls), len(rs)
    h = n+m
    dim = h+len(compatible)+1
    # Variables: two local laws, compatible joint mask masses, and signed
    # slack above 3/8. Maximize slack; a negative optimum is an obstruction.
    E = np.zeros((18,dim), dtype=int)
    E[0,:n] = E[1,n:h] = 1
    for k,a in enumerate(lm):
        E[2+a,k] = 1
    for k,b in enumerate(rm):
        E[10+b,n+k] = 1
    for k,(a,b) in enumerate(compatible):
        E[2+a,h+k] = E[10+b,h+k] = -1
    C = np.zeros((20,dim), dtype=int)
    for v in range(10):
        C[v,:n] = [-((s >> v) & 1) for s in ls]
        C[10+v,n:h] = [-((s >> v) & 1) for s in rs]
    C[:,-1] = 1
    c = np.zeros(dim)
    c[-1] = -1
    res = linprog(c, A_ub=C, b_ub=np.full(20,-3/8),
                  A_eq=E, b_eq=[1,1]+[0]*16,
                  bounds=[(0,None)]*(dim-1)+[(None,None)], method="highs-ds")
    assert res.success, (i,j,perm,res.message)

    z,d = integerize(res.x)
    p = target + F(z[-1],d)
    assert min(z[:-1]) >= 0 and p > 0
    x,y,t = z[:n],z[n:h],z[h:-1]
    assert sum(x) == sum(y) == sum(t) == d
    for a in range(8):
        assert sum(w for w,k in zip(x,lm) if k == a) == sum(
            w for w,(b,_) in zip(t,compatible) if b == a)
        assert sum(w for w,k in zip(y,rm) if k == a) == sum(
            w for w,(_,b) in zip(t,compatible) if b == a)
    for ss,law in [(ls,x),(rs,y)]:
        for v in range(10):
            assert sum(w for w,s in zip(law,ss) if (s >> v) & 1) >= p*d

    u,e = integerize(-res.ineqlin.marginals)
    assert min(u) >= 0 and sum(u) == e
    def maxima(ss,mm,weights):
        best = [None]*8
        for s,a in zip(ss,mm):
            val = sum(w for v,w in enumerate(weights) if (s >> v) & 1)
            if best[a] is None or val > best[a]:
                best[a] = val
        return best
    def joined_max(weights):
        L = maxima(ls,lm,weights[:10])
        R = maxima(rs,rm,weights[10:])
        return max(L[a]+R[b] for a,b in compatible
                   if L[a] is not None and R[b] is not None)
    M = joined_max(u)
    assert F(M,sum(u)) == p, (i,j,perm,p,M,u)
    alpha = joined_max([1]*20)
    if p < target:
        full = [s | (r << 10) for s,a in zip(ls,lm) for r,b in zip(rs,rm) if not (a & b)]
        assert M == max(sum(w for v,w in enumerate(u) if (s >> v) & 1) for s in full)
        assert 8*M < 3*sum(u)
        print("COUNTEREXAMPLE:", i,j,perm, "edges", sorted(g.edges()), "u", u,
              "global independent sets",len(full),"alpha_u",M,"sum_u",sum(u), flush=True)
    return 1/p, alpha, (i,j,perm), (u,M,sum(u))

hist = Counter()
alphas = Counter()
example = {}
by_pair = Counter()
rejected = 0
for i,j in combinations_with_replacement(range(len(data)),2):
    vals = []
    for perm in permutations(range(3)):
        result = solve(i,j,perm)
        if result is None:
            rejected += 1
            continue
        q,alpha,key,dual = result
        hist[q] += 1
        alphas[alpha] += 1
        vals.append(q)
        example.setdefault(q,(key,alpha,dual))
    by_pair[tuple(sorted(set(vals)))] += 1
print("planar matchings:",sum(hist.values()),"nonplanar:",rejected)
print("exact joined chi_f histogram:",[(str(q),hist[q]) for q in sorted(hist)])
print("exact joined alpha histogram:",sorted(alphas.items()))
print("unordered patch pairs by spectrum over six matchings:",
      [(tuple(map(str,qs)),k) for qs,k in sorted(by_pair.items())])
print("representatives (0-based patch indices and right-terminal permutation):")
for q in sorted(example):
    print(str(q),example[q])
```
