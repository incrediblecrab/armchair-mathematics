```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb, prod
import networkx as nx

P = 998244353
points = (3, 243)
max_n = 3 * 9 + 2 + 5

def rooted(adj, v, parent=-1):
    return tuple(sorted(rooted(adj, w, v) for w in adj[v] if w != parent))

@cache
def order(t):
    return 1 + sum(map(order, t))

@cache
def free_code(t):
    n = order(t)
    while True:
        for i, b in enumerate(t):
            if 2 * order(b) >= n:
                a = t[:i] + t[i+1:]
                if 2 * order(b) == n:
                    return (2, *sorted((a, b)))
                t = tuple(sorted((*b, a)))
                break
        else:
            return (1, t)

def evaluator(mod, h):
    @cache
    def message(t):
        b = [0, 1]
        for c in t:
            cb, cs = message(c)
            out = [0] * (len(b) + len(cb) - 1)
            for i, bi in enumerate(b):
                if bi:
                    out[i] += bi * cs
                    for j in range(1, len(cb)):
                        out[i+j] -= bi * cb[j]
            b = [a % mod for a in out]
        return tuple(b), sum(a * h[j] for j, a in enumerate(b)) % mod
    return message

hs = [[0] + [pow((1 - pow(q, j, P)) % P, -1, P)
             for j in range(1, max_n + 1)] for q in points]
evaluators = [evaluator(P, h) for h in hs]

# Exact fallback: encode D_n S_T in balanced radix 2^w.
# Its degree is at most deg(D_n)-n by the component expansion.
@cache
def exact_numerator(t):
    n = order(t)
    d = n * (n - 1) // 2
    # |[q^i]D_n S_T| <= 2^n * binom(d+n,n) for i <= d.
    w = (comb(d+n, n) << n).bit_length() + 1
    base = 1 << w
    mod = 1 << (w * (d+1))
    h = [0] + [sum(1 << (w*j*k) for k in range(d//j + 1))
               for j in range(1, n+1)]
    ev = evaluator(mod, h)
    value = ev(t)[1]
    ev.cache_clear()
    for j in range(1, n+1):
        value = (value - (value << (w*j))) % mod
    digits = []
    for _ in range(d+1):
        a = value % base
        if a >= base//2:
            a -= base
        digits.append(a)
        value = (value-a)//base
    return tuple(digits)

grafts = {}
for k in range(1, 6):
    for g in ([nx.empty_graph(1)] if k == 1 else nx.nonisomorphic_trees(k)):
        for s in g:
            grafts.setdefault(rooted(g, s), (sorted(g.edges()), s))
assert sorted(Counter(map(order, grafts)).items()) == list(enumerate((1,1,2,4,9), 1))
assert exact_numerator(((),)) == (0, 2)  # D_2 S_{K_2} = 2q

def make_core(edges, m, x, y):
    u, v = 3*m, 3*m+1
    a = [[] for _ in range(3*m+2)]
    def edge(i, j):
        a[i].append(j)
        a[j].append(i)
    for off in (0, m, 2*m):
        for i, j in edges:
            edge(off+i, off+j)
    for i, j in ((y,u), (u,m+x), (m+y,v), (v,2*m+x)):
        edge(i,j)
    return rooted(a, u), rooted(a, v)

all_pairs = set()
all_survivors = set()
for m in range(5, 10):
    good = [g for g in grafts if 3*m+2+order(g) >= 20]
    C = Counter()
    pairs = {}
    core_first = {}
    for R in nx.nonisomorphic_trees(m):
        C["R"] += 1
        edges = sorted(R.edges())
        for x, y in permutations(range(m), 2):
            C["ordered_ports"] += 1
            C["eligible_comparisons"] += len(good)
            U, V = make_core(edges, m, x, y)
            assert sorted(map(free_code, U)) == sorted(map(free_code, V))
            if U == V:
                C["automorphic_ports"] += 1
                C["isomorphic_outputs"] += len(good)
                continue
            shifts, differences = [], []
            for h, ev in zip(hs, evaluators):
                bu, su = ev(U)
                bv, sv = ev(V)
                d = tuple((a-b) % P for a, b in zip(bu, bv, strict=True))
                assert su == sv and d[1] == 0
                differences.append(d)
                shifts.append([0] + [sum(a*h[j+k] for j, a in enumerate(d)) % P
                                     for k in range(1,6)])
            first = next((j for j, a in enumerate(zip(*differences)) if any(a)), 0)
            corekey = tuple(sorted((U,V)))
            assert core_first.setdefault(corekey, first) == first
            for g in good:
                tu, tv = (tuple(sorted((*t, g))) for t in (U,V))
                cu, cv = free_code(tu), free_code(tv)
                delta = tuple(-sum(a*s[k] for k, a in enumerate(ev(g)[0])) % P
                              for ev, s in zip(evaluators, shifts))
                if cu == cv:
                    assert delta == (0,0)
                    C["isomorphic_outputs"] += 1
                    continue
                C["noniso_ordered_comparisons"] += 1
                if C["noniso_ordered_comparisons"] == 1:
                    vals = [(ev(tu)[1], ev(tv)[1]) for ev in evaluators]
                    assert tuple((a-b) % P for a,b in vals) == delta
                    if m == 5:
                        print("sample: R_edges,ports,G_edges_and_root,n,(Su,Sv) at each q:",
                              edges,(x,y),grafts[g],order(tu),vals, flush=True)
                key = tuple(sorted((cu,cv)))
                oriented = delta if cu < cv else tuple(-a % P for a in delta)
                assert pairs.setdefault(key, oriented) == oriented
                if not any(delta):
                    print("SURVIVOR: R_edges,ports,G_edges_and_root,free_codes,first_message_difference:",
                          edges, (x,y), grafts[g], (cu,cv), first, flush=True)
                    if key not in all_survivors:
                        all_survivors.add(key)
                        A, B = exact_numerator(tu), exact_numerator(tv)
                        unequal = next((i for i in range(len(A)) if A[i] != B[i]), None)
                        if unequal is None:
                            print("EXACT EQUALITY, common D_n*S ascending:", A, flush=True)
                        else:
                            print("EXACT INEQUALITY, first degree and coefficients:",
                                  unequal,A[unequal],B[unequal], flush=True)
    assert C["eligible_comparisons"] == C["noniso_ordered_comparisons"] + C["isomorphic_outputs"]
    ties = [sum(ds[i] == 0 for ds in pairs.values()) for i in range(2)]
    products = [1,1]
    for ds in pairs.values():
        for i, a in enumerate(ds):
            products[i] = products[i] * a*a % P
    all_pairs.update(pairs)
    print("m",m,dict(C),"distinct_root_pairs",len(core_first),
          "first_nonzero_z_degree_histogram(0=both_messages_tie)",dict(sorted(Counter(core_first.values()).items())),
          "distinct_noniso_output_pairs",len(pairs),"ties_at_each_q",ties,
          "ties_at_both",sum(not any(ds) for ds in pairs.values()),
          "products_of_squared_differences",products, flush=True)
print("global distinct nonisomorphic pairs:",len(all_pairs),
      "global two-point survivors:",len(all_survivors))
```
