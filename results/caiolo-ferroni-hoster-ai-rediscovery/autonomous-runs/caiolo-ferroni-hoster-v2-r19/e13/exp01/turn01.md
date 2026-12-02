```python
from collections import Counter
from itertools import accumulate, permutations
from math import comb, gcd
import networkx as nx

N = 18
step = tuple((N + 1)**j for j in range(4))
neighborhoods = ((0, 1), (0, 2), (1, 2), (0, 1, 2))
samples = {(0, 0, 6, 3), (0, 1, 5, 3), (2, 2, 2, 3), (0, 1, 14, 3)}

def encode(a):
    return sum(x*y for x, y in zip(a, step))

def graph(a):
    G = nx.Graph()
    G.add_nodes_from(range(3))
    v = 3
    for T, m in zip(neighborhoods, a):
        for _ in range(m):
            G.add_edges_from((u, v) for u in T)
            v += 1
    return G

def profiles():
    for t in range(N + 1):
        for k in range(N - t + 1):
            for j in range(min(k, N-t-k) + 1):
                for i in range(min(j, N-t-k-j) + 1):
                    yield (i, j, k, t)

canon, rank = {}, {}
nprofiles = 0
for a in profiles():
    nprofiles += 1
    G = graph(a)
    if nx.has_bridges(G):
        continue
    rank[a] = G.number_of_edges() - len(G) + nx.number_connected_components(G)
    for p in set(permutations(a[:3])):
        canon[encode(p + (a[3],))] = a

# Each multiplication adds one labeled right vertex. A triple can
# disappear, stay a triple, or become any of the three labeled pairs.
def multiply(row, shifts):
    out = row.copy()
    for shift in shifts:
        for b, m in row.items():
            key = b + shift
            out[key] = out.get(key, 0) + m
    return out

def powers(row, shifts, limit):
    yield 0, row
    for i in range(1, limit + 1):
        row = multiply(row, shifts)
        yield i, row

def rows():
    for t, rt in powers({0: 1}, step, N):
        for k, rk in powers(rt, (step[2],), N-t):
            for j, rj in powers(rk, (step[1],), min(k, N-t-k)):
                for i, ri in powers(rj, (step[0],), min(j, N-t-k-j)):
                    yield (i, j, k, t), ri

def gamma(h):
    n = len(h) - 1
    rem = list(h)
    g = []
    for j in range(n//2 + 1):
        v = rem[j]
        g.append(v)
        for k in range(n-2*j+1):
            rem[j+k] -= v*comb(n-2*j, k)
    assert not any(rem) and g[0] > 0
    while g[-1] == 0:
        g.pop()
    return g

# Positive rescalings preserve Sturm signs, including at the endpoints.
def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [v//d for v in p] if d != 1 else p

def negrem(a, b):
    scale = abs(b[-1])
    sign = 1 if b[-1] > 0 else -1
    while len(a) >= len(b):
        shift = len(a) - len(b)
        q = sign*a[-1]
        a = [scale*v for v in a]
        for j, v in enumerate(b):
            a[j+shift] -= q*v
        a = primitive(a)
    return [-v for v in a]

def variations(vals):
    signs = [v > 0 for v in vals if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    f = primitive(g.copy())
    seq = [f]
    if len(f) > 1:
        seq.append(primitive([i*f[i] for i in range(1, len(f))]))
        while len(seq[-1]) > 1:
            rem = negrem(seq[-2], seq[-1])
            if not rem:
                from sympy import Poly, symbols, ZZ
                z = symbols("z")
                p = Poly.from_list(f[::-1], z, domain=ZZ).sqf_part()
                sf = [int(v) for v in reversed(p.all_coeffs())]
                assert len(sf) < len(f)
                return sturm(sf)
            seq.append(rem)
    return (len(f)-1,
            variations(p[-1] * (-1)**(len(p)-1) for p in seq),
            variations(p[0] for p in seq))

H = {}
stats = Counter()
by_size = Counter()
ranks = Counter()
failures = []
for a, row in rows():
    if a not in rank:
        continue
    r = rank[a]
    if not r:
        assert a == (0, 0, 0, 0)
        H[a] = (1,)
        continue

    # Q H* = R, with Q_j=(-1)^j(1+...+x^j), R_j=(-x)^j.
    # Group the strict substates by their nullity before multiplying by Q_j.
    sums = {}
    full = encode(a)
    assert row[full] == 1
    for key, m in row.items():
        b = canon.get(key)
        if b is None or key == full:
            continue
        s = rank[b]
        assert s < r
        h = H[b]
        if s not in sums:
            sums[s] = [0]*len(h)
        acc = sums[s]
        for i, v in enumerate(h):
            acc[i] += m*v
    delta = [0]*(r+2)
    for s, acc in sums.items():
        gap = r-s
        sign = 1 if gap % 2 else -1
        for i, v in enumerate(acc):
            delta[i] += sign*v
            delta[i+gap+1] -= sign*v
    h = list(accumulate(delta[:r+1]))
    h[r] += (-1)**r
    assert h.pop() == 0 and h == h[::-1] and h[0] > 0
    H[a] = tuple(h)
    g = gamma(h)
    d, vm, v0 = sturm(g)
    passed = vm-v0 == d
    stats["tested_positive_rank"] += 1
    stats["passed"] += int(passed)
    stats["full_gamma_degree"] += int(len(g)-1 == (r-1)//2)
    stats["square_free"] += int(d == len(g)-1)
    stats["variations_equal_(d,0)"] += int((vm, v0) == (d, 0))
    stats["mixed_triple_and_pair"] += int(a[3] > 0 and a[2] > 0)
    stats["mixed_pair_spread_at_least_8"] += int(a[3] > 0 and a[2]-a[0] >= 8)
    by_size[sum(a)] += 1
    ranks[r] += 1
    if not passed:
        failures.append((a, r, g, d, vm, v0))
    if a in samples:
        print("sample (a,rank,gamma_low_to_high,sf_degree,Vminus,Vzero):",
              a, r, g, d, vm, v0, flush=True)

assert len(H) == len(rank) and H[(0, 0, 4, 0)] == (3, 11, 3)
print("canonical profiles:", nprofiles, "bridgeless incl empty:", len(rank))
print("statistics:", dict(stats))
print("positive-rank counts by number of right vertices:", sorted(by_size.items()))
print("maximum rank:", max(ranks), "number at maximum:", ranks[max(ranks)])
print("failure count:", len(failures), "first exact certificates:", failures[:5])
```
