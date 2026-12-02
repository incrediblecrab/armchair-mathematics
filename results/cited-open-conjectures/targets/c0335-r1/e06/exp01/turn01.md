```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
import networkx as nx
import sympy as S

# Distances are on real vertices only. The midpoint occurs only in K and L.
def audit_host(q, h):
    V = [(w,) + a for j in range(h + 1) for w in range(2)
         for a in product(range(q), repeat=j)]
    idx = {v: i for i, v in enumerate(V)}
    N = len(V)
    I = S.eye(N)
    L = S.zeros(N)
    G = nx.Graph()
    G.add_edge((0,), (1,))
    for i, v in enumerate(V):
        if len(v) == 1:
            L[i, i] += 2
        else:
            k = idx[v[:-1]]
            L[i, i] += 1
            L[k, k] += 1
            L[i, k] -= 1
            L[k, i] -= 1
            G.add_edge(v, v[:-1])

    def overlap(u, v):
        k = 0
        for a, b in zip(u, v):
            if a != b:
                break
            k += 1
        return S.Rational(2*k - 1, 2) if k else 0

    K = S.Matrix(N, N, lambda i, j: overlap(V[i], V[j]))
    distances = dict(nx.all_pairs_shortest_path_length(G))
    D = S.Matrix(N, N, lambda i, j: distances[V[i]][V[j]])
    d = K.diagonal().T
    one = S.ones(N, 1)
    assert K*L == I and D == d*one.T + one*d.T - 2*K

    t = S.Rational(7, 3)
    p = [None]*(h + 1)
    for j in range(h, -1, -1):
        conductance_to_parent = 2 if j == 0 else 1
        p[j] = 2 + conductance_to_parent*t
        if j < h:
            p[j] += q*t*(1 - t/p[j+1])
    assert all(x > t for x in p)

    E = S.zeros(N)
    for i, u in enumerate(V):
        for k, v in enumerate(V):
            if v[:len(u)] == u:
                E[i, k] = S.prod(t/p[r] for r in range(len(u), len(v)))
    Binv = E.T*S.diag(*(1/p[len(v)-1] for v in V))*E
    assert (t*L + 2*I)*Binv == I
    Ainv = (I - 2*Binv)/t
    assert (t*I + 2*K)*Ainv == I
    correction = (t*I - D).inv() - Ainv
    seen = {}
    for i, u in enumerate(V):
        for k, v in enumerate(V):
            key = (len(u)-1, len(v)-1)
            assert correction[i, k] == seen.setdefault(key, correction[i, k])
    print("host", (q, h), "real vertices", N, "pivots endpoint-to-leaf", p)

for q, h in [(2, 0), (2, 1), (2, 3), (3, 2), (4, 2)]:
    audit_host(q, h)

# A wing is the sorted tuple of its child wings; () is a real leaf.
def wings(q, h):
    W = [()]
    for _ in range(h):
        W = sorted(s for k in range(q+1)
                   for s in combinations_with_replacement(W, k))
    return W

@cache
def profile(w):
    children = list(map(profile, w))
    return (1,) + tuple(sum(p[j] for p in children if j < len(p))
                        for j in range(max(map(len, children), default=0)))

@cache
def arity(w):
    return max([len(w)] + list(map(arity, w)))

def edge_profile(pair):
    a, b = map(profile, pair)
    return tuple((a[j] if j < len(a) else 0) + (b[j] if j < len(b) else 0)
                 for j in range(max(len(a), len(b))))

@cache
def prefix(q, m):
    children = [[], []]
    level = [0, 1]
    for count in m[1:]:
        nxt = []
        for k in range(count):
            nxt.append(len(children))
            children[level[k//q]].append(len(children))
            children.append([])
        level = nxt
    def shape(i):
        return tuple(sorted(shape(v) for v in children[i]))
    return tuple(sorted((shape(0), shape(1))))

@cache
def parents(pair):
    par = [-1, 0]  # the original, unit-length central edge
    def attach(i, w):
        for child in w:
            v = len(par)
            par.append(i)
            attach(v, child)
    attach(0, pair[0])
    attach(1, pair[1])
    return tuple(par)

def D_times(par, x):
    s = x.copy()
    for i in range(len(s)-1, 0, -1):
        s[par[i]] += s[i]
    y = [sum(s[1:])] + [0]*(len(s)-1)
    for i in range(1, len(s)):
        y[i] = y[par[i]] + s[0] - 2*s[i]
    return y

@cache
def wiener(pair):
    par = parents(pair)
    return sum(D_times(par, [1]*len(par)))//2

@cache
def bounds(pair, k):
    par = parents(pair)
    x = [1]*len(par)
    for _ in range(k):
        x = D_times(par, x)
    y = D_times(par, x)
    lo = hi = 0
    for i in range(1, len(x)):
        if y[i]*x[lo] < y[lo]*x[i]:
            lo = i
        if y[i]*x[hi] > y[hi]*x[i]:
            hi = i
    return Fraction(y[lo], x[lo]), Fraction(y[hi], x[hi])

for q, h in [(2, 3), (3, 2), (4, 2)]:
    stats = Counter()
    failures = []
    for T in combinations_with_replacement(wings(q, h), 2):
        if max(map(arity, T)) != q:
            continue
        m = edge_profile(T)
        P = prefix(q, m)
        assert edge_profile(P) == m and max(map(arity, P)) == q
        stats["edge-rooted classes"] += 1
        if T == P:
            stats["already prefix"] += 1
            continue
        n = sum(m)
        s = max(sum(profile(w)) for w in T)
        Smax = sum(min(a, q**j) for j, a in enumerate(m))
        assert max(sum(profile(w)) for w in P) == Smax
        central_gain = s*(n-s) - Smax*(n-Smax)
        gain = wiener(T) - wiener(P)
        assert gain >= central_gain >= 0
        stats["strict Wiener decrease"] += int(gain > 0)
        stats["strict central-edge decrease"] += int(central_gain > 0)
        for k in (0, 1, 3, 7, 15, 31, 63):
            if bounds(P, k)[1] < bounds(T, k)[0]:
                stats[f"spectral separation at k={k}"] += 1
                break
        else:
            failures.append((T, P))
    print("exhaustive (Delta, max endpoint-depth)", (q+1, h),
          dict(stats), "unseparated", len(failures), failures[:1])

def wing_from_leaf_counts(counts):
    return tuple(sorted(((),)*c for c in counts))

T = tuple(sorted(map(wing_from_leaf_counts, [(2, 1), (2, 0)])))
P = prefix(2, edge_profile(T))
for k in range(32):
    if bounds(P, k)[1] < bounds(T, k)[0]:
        print("explicit n=11: profile", edge_profile(T),
              "prefix leaf counts", [tuple(map(len, w)) for w in P],
              "W(T),W(P)", (wiener(T), wiener(P)), "k", k,
              "rho(P) bounds", bounds(P, k), "rho(T) bounds", bounds(T, k))
        break
```
