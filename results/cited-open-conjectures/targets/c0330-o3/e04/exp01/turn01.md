```python
from itertools import combinations
from collections import Counter
from math import comb
import networkx as nx
import sympy as sp

def bit(i):
    return 1 << i

def graph(n, edges):
    g = [0] * n
    for i, j in edges:
        g[i] |= bit(j)
        g[j] |= bit(i)
    return g

def clique(g, S, k):
    if k == 0:
        return True
    while S.bit_count() >= k:
        z = S & -S
        S ^= z
        if clique(g, S & g[z.bit_length()-1], k-1):
            return True
    return False

# Direct local repair test, not a saturation test. W induces the complement
# of a star of degree p; X is the spoke set at its hub w. For r=1, give
# every non-X row a spoke at u, so the repair of wu MUST use the root.
s, t, d = 4, 2, 5
v, w, u = 0, 1, 2
W, A = list(range(1, 7)), list(range(7, 12))
AE = list(combinations(A, 2))
for r in range(1, s+1):
    p = t+r-1
    minima, accepted, root_essential = [], 0, 0
    for x in range(d+1):
        X = set(A[:x])
        edges = [(v, j) for j in W]
        edges += [(i, j) for i, j in combinations(W, 2)
                  if not (i == w and j in W[1:p+1])]
        edges += [(a, j) for a in A for j in W
                  if not (j == w and a in X)
                  and not (r == 1 and j == u and a not in X)]
        base = graph(12, edges)
        best = None
        for mask in range(1 << len(AE)):
            g = base.copy()
            for h, (a, b) in enumerate(AE):
                if mask & bit(h):
                    g[a] |= bit(b)
                    g[b] |= bit(a)
            if not all(clique(g, g[w] & g[j], s) for j in W[1:p+1]):
                continue
            if not all(clique(g, g[w] & g[a], s) for a in X):
                continue
            b = mask.bit_count()
            assert b >= comb(r, 2) + r*x
            accepted += 1
            root_essential += not clique(g, g[w] & g[u] & ~bit(v), s)
            best = b if best is None else min(best, b)
        minima.append(best)
    assert minima == [comb(r, 2)+r*x if d-x >= r else None for x in range(d+1)]
    assert root_essential == (accepted if r == 1 else 0)
    print("local repairs: r, minima by x=0..5, accepted, root essential:",
          r, minima, accepted, root_essential)

# Exact symbolic checks of the unbounded eliminations.
t, d, k, q, L, p, x = sp.symbols("t d k q L p x", integer=True)
B = lambda z: z*(z-1)*sp.S.Half
m = d+t+1
R = (t-1)*d+B(t)+q
r = p+1-t
assert sp.expand(B(m-1)+q-B(d+1)-R) == 0
assert sp.expand(2*((m-k)*d+B(k-1)+1-B(m-1)-q)
                 - ((d-k+1)*(d-k+2)-t*(t-1)-2*q+2)) == 0
assert sp.expand((p+x+L**2-B(t)-q)-(B(r)+r*x)
                 - (t+L**2-B(t)-q-B(p-t)-(p-t)*x)) == 0

T, D, Q = sp.symbols("T D Q", nonnegative=True)
def positive(name, expr, sub):
    poly = sp.Poly(sp.expand(expr.subs(sub, simultaneous=True)), T, D, Q)
    assert poly.coeff_monomial(1) > 0 and all(c >= 0 for c in poly.coeffs())
    print(name, ":", poly.as_expr())

# If all mandatory degrees were <=t-1, P <= (t-L)(t-1).
for ell in (0, 1):
    positive("mandatory degree >= t, L="+str(ell),
             2*R-t*d-2*ell**2-(t-ell)*(t-1),
             {t:T+3, d:T+5+D, q:1+Q})
positive("(*) impossible for t>=4,L<=1", B(t)+q-t-1, {t:T+4, q:1+Q})
g = 2*L**2-(L-2)*(t+1)-t*(t-1)-2*q
assert sp.diff(g, L, 2) == 4
for endpoint in (2, t-1):
    positive("negative convex endpoint "+str(endpoint), -g.subs(L, endpoint),
             {t:T+4, q:1+Q})
positive("f > t(t-1) when L=t", 2*R-t*d-2*t*(t-1),
         {t:T+4, d:T+6+D, q:1+Q})
positive("incompatible small-k degree bounds", (t-1)*(t**2-2)-(t**2+2),
         {t:T+4})
assert sp.expand((t-2)*(t+4)-(t*t+t-2*q) - (t-8+2*q)) == 0
triples = []
for qq in range(1, 3):  # t>=4 and t<=8-2q
    for tt in range(4, 8-2*qq+1):
        lo = max(tt+4, (tt*(tt-1)+2*qq+1)//2)
        hi = (tt*tt+tt-2*qq)//(tt-2)
        triples += [(tt, dd, qq) for dd in range(lo, hi+1)]
print("all large-t residual (t,d,q):", triples)

# For t=2,L=1, p>=2q and (*) implies p<=4. p=2 leaves
# x=d-2 unbounded. For p>=3 the following ranges have no arbitrary cap.
small = []
for pp in (3, 4):
    for qq in range(1, pp//2+1):
        xmax = (2-qq-comb(pp-2, 2))//(pp-2)
        for xx in range(xmax+1):
            for dd in range(max(pp+xx, 7 if qq == 1 else 4), xx+2*pp-2*qq+1):
                small.append((pp, qq, xx, dd))
print("t=2,L=1,p>=3 residuals:", small)

def covers(g, size):
    ans = []
    for C in combinations(range(len(g)), size):
        c = sum(map(bit, C))
        if all((c & bit(i)) or not (adj & ~c) for i, adj in enumerate(g)):
            ans.append(c)
    return ans

# t=2 on the smallest possible W (s=4). Use all labelled F, not a
# catalogue of guessed shapes. An F-isolate must occur in a containing cover.
E6 = list(combinations(range(6), 2))
shapes = Counter()
for mask in range(1 << len(E6)):
    f = mask.bit_count()
    if not 2 <= f <= 4:
        continue
    F = graph(6, (e for j, e in enumerate(E6) if mask & bit(j)))
    cs = covers(F, 2)
    if not cs:
        continue
    M, U = 63, 0
    for c in cs:
        M &= c
        U |= c
    if any(not a and not (U & bit(i)) for i, a in enumerate(F)):
        continue
    ell = 2-M.bit_count()
    ps = sorted(a.bit_count() for i, a in enumerate(F) if M & bit(i))
    if ((ell == 2 and f == 2 and covers(F, 1)) or
        (ell == 1 and ps == [2] and f == 3) or
        (ell == 0 and max(ps) <= 2)):
        shapes[ell, tuple(sorted(a.bit_count() for a in F)), len(cs)] += 1
print("t=2 residual labelled F by (L,degree sequence,#covers):", dict(shapes))

# t=s=4, fixed cover 0..3. Since f>=15 and sum of its degrees <=16,
# it has <=1 internal edge and <=2 missing cross edges. This is exhaustive.
cross = [(i, j) for i in range(4) for j in range(4, 8)]
inside = list(combinations(range(4), 2))
Fcounts, obstruction_counts = Counter(), Counter()
for internal in [()] + [(e,) for e in inside]:
    for nm in range(3):
        for miss in combinations(cross, nm):
            edges = list(internal) + [e for e in cross if e not in miss]
            if len(edges) < 15:
                continue
            F = graph(8, edges)
            if max(a.bit_count() for a in F) > 4:
                continue
            cs = covers(F, 4)
            M = 255
            for c in cs:
                M &= c
            Fcounts[len(edges), len(internal), len(cs), M.bit_count()] += 1
            if M:
                continue
            assert set(cs) == {15, 240}
            for h in range(3):
                for O in combinations(range(8), h):  # superset of columns ever omitted
                    safe = sum(i not in O and j not in O and
                               F[i].bit_count() == F[j].bit_count() == 4
                               for i, j in edges)
                    obstruction_counts[safe] += 1
print("four-cover F by (f,internal,#covers,|M|):", dict(Fcounts))
print("omission profiles, minimum #F-edges with only v common:",
      sum(obstruction_counts.values()), min(obstruction_counts))
assert min(obstruction_counts) > 0

# Diameter endpoints at distance D>=3: a vertex with projection j and
# off-diameter distance h needs j+h<=2 and D-j+h<=2, so D<=4.
print("t=1 possible (projection,height) for a different color:",
      {D:[(j,h) for j in range(D+1) for h in range(3)
          if max(j,D-j)+h <= 2] for D in (3,4)})

def path(g, k):
    def extend(i, used, left):
        if not left:
            return True
        S = g[i] & ~used
        while S:
            z = S & -S
            S ^= z
            if extend(z.bit_length()-1, used|z, left-1):
                return True
        return False
    return any(extend(i, bit(i), k-1) for i in range(len(g)))

def repair_count(g, k):
    if path(g, k):
        return None
    good = missing = 0
    for i, j in combinations(range(len(g)), 2):
        if g[i] & bit(j):
            continue
        missing += 1
        g[i] ^= bit(j)
        g[j] ^= bit(i)
        good += path(g, k)
        g[i] ^= bit(j)
        g[j] ^= bit(i)
    return good, missing

best = {}
for H in nx.graph_atlas_g():
    n = len(H)
    for k0 in range(3, min(n,5)+1):
        e = H.number_of_edges()
        if e >= best.get((n,k0), 100):
            continue
        z = repair_count(graph(n,H.edges()), k0)
        if z is not None and z[0] == z[1]:
            best[n,k0] = e
print("exact path q through m=7:", {k0:[n-best[n,k0] for n in range(k0,8)]
                                      for k0 in (3,4,5)})
for n, k0, edges in [
    (8,5,[(0,1),(0,2),(0,3),(1,4),(1,5),(6,7)]),
    (10,6,[(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9)])]:
    z = repair_count(graph(n,edges),k0)
    assert z == (comb(n,2)-len(edges),)*2
    print("threshold construction (m,k,e,repairs/missing):", n,k0,len(edges),z)
```
