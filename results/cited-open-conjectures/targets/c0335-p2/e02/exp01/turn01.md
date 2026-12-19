```python
from fractions import Fraction as F
from itertools import combinations
from operator import mul
from functools import lru_cache
import networkx as nx

V = range(14)
C_marks, B_marks = (13,), (12, 13)

def target(marks):
    return tuple((3 if len(marks) == 1 else 4) if v in marks else 5 for v in V)

def rooted(H, root):
    order, parent, children = [root], [-1]*14, [[] for _ in V]
    for v in order:
        for u in H[v]:
            if u != parent[v]:
                order.append(u)
                parent[u] = v
                children[v].append(u)
    return order[::-1], parent, children

def plans(H):
    return [rooted(H, r) for r in nx.center(H)]

def marked_key(ps, t):
    keys = []
    for post, _, children in ps:
        enc = [""]*14
        for v in post:
            enc[v] = str(t[v]) + "(" + "".join(sorted(enc[u] for u in children[v])) + ")"
        keys.append(enc[post[-1]])
    return min(keys)

def wiener(post, parent, leaves):
    s = [1+k for k in leaves]
    w = 42*55
    for v in post[:-1]:
        w += s[v]*(56-s[v])
        s[parent[v]] += s[v]
    assert s[post[-1]] == 56
    return w

def quotient(H, leaves, w):
    dist = dict(nx.all_pairs_shortest_path_length(H))
    cells = [(i, 0, 1) for i in V] + [(i, 1, k) for i, k in enumerate(leaves) if k]
    Q = [[size*(dist[i][j]+a+b) - 2*int(i == j and a == b == 1)
          for j, b, size in cells] for i, a, _ in cells]
    assert sum(c[2]*sum(row) for c, row in zip(cells, Q)) == 2*w
    return Q

def bounds(Q, m):
    x = [1]*len(Q)
    for _ in range(m):
        x = [sum(map(mul, row, x)) for row in Q]
    ratios = [F(sum(map(mul, row, x)), xi) for row, xi in zip(Q, x)]
    return min(ratios), max(ratios)

def exact_root(Q):
    from sympy import Matrix
    return Matrix(Q).charpoly().as_poly().real_roots(radicals=False)[-1]

def outward(lo, hi, scale=10**12):
    return (lo*scale).__floor__(), (hi*scale).__ceil__(), scale

H0 = nx.Graph([(0,i) for i in range(1,6)] + [(1,i) for i in range(6,10)]
              + [(2,i) for i in range(10,14)])
p0 = plans(H0)
ck, bk = (marked_key(p0, target(m)) for m in (C_marks, B_marks))
lc = [target(C_marks)[v]-H0.degree(v) for v in V]
wc = wiener(*p0[0][:2], lc)
assert wc == 6457
QC = quotient(H0, lc, wc)
cb = lru_cache(None)(lambda m: bounds(QC, m))
croot = lru_cache(None)(lambda: exact_root(QC))
m0 = 24
L0, U0 = cb(m0)
print("C: W, exact L,U, outward interval (lo,hi,den):", wc, L0, U0, outward(L0,U0))

assignments = [(j, m, target(m)) for j in (0,1) for m in combinations(V,j+1)]
raw, unique, skipped, screened = ([0,0] for _ in range(4))
wcut = [None,None]
survivors = [[],[]]
cores = allowed = 0
for H in nx.nonisomorphic_trees(14):
    cores += 1
    deg = [H.degree(v) for v in V]
    if max(deg) > 5:
        continue
    allowed += 1
    ps = plans(H)
    seen = set()
    for j, marks, t in assignments:
        if any(deg[v] > t[v] for v in marks):
            continue
        raw[j] += 1
        key = marked_key(ps,t)
        if key in seen:
            continue
        seen.add(key)
        unique[j] += 1
        if key == ck:
            skipped[j] += 1
            continue
        leaves = [d-h for d,h in zip(t,deg)]
        w = wiener(*ps[0][:2], leaves)
        if w*U0.denominator >= 28*U0.numerator:
            screened[j] += 1
            wcut[j] = w if wcut[j] is None else min(w,wcut[j])
            continue

        Q = quotient(H, leaves, w)
        m = m0
        cl, cu = cb(m)
        lo, hi = bounds(Q,m)
        tie = False
        while not (lo > cu or hi < cl):
            if m == m0 and exact_root(Q) == croot():
                tie = True
                break
            m *= 2
            cl, cu = cb(m)
            lo, hi = bounds(Q,m)
        verdict = "equal" if tie else ("smaller" if hi < cl else "larger")
        edges = tuple(sorted(tuple(sorted(e)) for e in H.edges()))
        survivors[j].append((lo, hi, w, marks, edges, key == bk, verdict, m))
        if verdict == "smaller":
            print("COUNTEREXAMPLE: core edges, marks, W, exact U(T) < L(C):",
                  edges, marks, w, hi, cl)

assert cores == 3159 and skipped == [1,0]
assert [r[2] for r in survivors[1] if r[5]] == [6459]
print("unlabeled cores, cores of maximum degree <=5:", cores, allowed)
for j, group in enumerate(survivors):
    assert unique[j] == skipped[j] + screened[j] + len(group)
    print("marks:", ("one 3","two 4s")[j],
          "valid assignments, isomorphism classes, skipped C, Wiener rejects, survivors:",
          raw[j], unique[j], skipped[j], screened[j], len(group))
    print("minimum rejected W:", wcut[j], "survivor comparisons to C:",
          {v:sum(r[6] == v for r in group) for v in ("larger","equal","smaller")})
    lows = [r[0] for r in group]
    if wcut[j] is not None:
        lows.append(F(wcut[j],28))
    if lows:
        print("certified lower bound over all non-C realizations:", min(lows))
    for label, rows in [("all survivors",group),
                        ("non-breadth-first survivors",[r for r in group if not r[5]])]:
        if not rows:
            continue
        rows = sorted(rows)
        lo, hi, w, marks, edges, bfs, verdict, m = rows[0]
        print(label, "least lower bound: W, marks, edges, BFS, comparison, m:",
              w, marks, edges, bfs, verdict, m)
        print("outward rho interval and gap to C:", outward(lo,hi),
              outward(lo-cb(m)[1], hi-cb(m)[0]),
              "separated from all others in this survivor group:",
              len(rows) == 1 or hi < rows[1][0])
```
