```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="dual_chow_gain_"))
engine = r'''
from functools import cache
from itertools import combinations
from collections import Counter
from math import comb, gcd
import numpy as np
import sympy as sp

def bit(i, j):
    i, j = sorted((i, j))
    return 1 << (j*(j-1)//2+i)

def graph(edges):
    m = 0
    for i, j in edges:
        m |= bit(i, j)
    return m

@cache
def adj(n, m):
    a = [0]*n
    for j in range(n):
        for i in range(j):
            if m & bit(i, j):
                a[i] |= 1 << j
                a[j] |= 1 << i
    return tuple(a)

@cache
def canon(n, m):
    if not m or m == (1 << comb(n, 2))-1:
        return m
    a = adj(n, m)
    def twins(i, j):
        return not ((a[i]^a[j]) & ~((1 << i)|(1 << j)))
    def search(cells):
        while True:
            masks = [sum(1 << v for v in c) for c in cells]
            nxt = []
            for c in cells:
                buckets = {}
                for v in c:
                    key = tuple((a[v]&s).bit_count() for s in masks)
                    buckets.setdefault(key, []).append(v)
                nxt.extend(buckets[k] for k in sorted(buckets))
            if len(nxt) == len(cells):
                break
            cells = nxt
        for p, c in enumerate(cells):
            if all(twins(c[0], v) for v in c[1:]):
                continue
            reps = []
            for v in c:
                if not any(twins(v, u) for u in reps):
                    reps.append(v)
            return min(search(cells[:p]+[[v], [u for u in c if u != v]]+cells[p+1:])
                       for v in reps)
        order = [v for c in cells for v in c]
        return sum(bit(i, j) for j in range(n) for i in range(j)
                   if a[order[i]] & (1 << order[j]))
    return search([list(range(n))])

@cache
def patterns(n):
    blocks = []
    rows = [[] for _ in range(n)]
    powers = [[] for _ in range(n)]
    def visit(i, e):
        if i == n:
            k = len(blocks)
            if k < n:
                rows[k].append(tuple(blocks))
                powers[k].append(e)
            return
        visit(i+1, e)                        # vertex i belongs to the zero set
        b = 1 << i
        for j in range(len(blocks)):
            blocks[j] ^= b
            visit(i+1, e+1)
            blocks[j] ^= b
        blocks.append(b)
        visit(i+1, e)
        blocks.pop()
    visit(0, 0)
    return [(np.asarray(row, dtype=np.int32).reshape(len(row), k),
             np.asarray(powers[k], dtype=np.int64)) for k, row in enumerate(rows)]

@cache
def transitions(n, m):
    a = adj(n, m)
    nbr = [0]*(1 << n)
    connected = [False]*(1 << n)
    for s in range(1, 1 << n):
        b = s & -s
        nbr[s] = nbr[s^b] | a[b.bit_length()-1]
        reach = b
        while True:
            t = reach | (nbr[reach] & s)
            if t == reach:
                break
            reach = t
        connected[s] = reach == s
    nbr = np.array(nbr, dtype=np.int32)
    connected = np.array(connected, dtype=bool)
    out = Counter()
    for k, (P, E) in enumerate(patterns(n)):
        ok = connected[P].all(axis=1)
        B, keys = P[ok], E[ok].copy()
        for j in range(1, k):
            neighbors = nbr[B[:, j]]
            for i in range(j):
                keys += ((neighbors & B[:, i]) != 0) * ((n+1)*bit(i, j))
        vals, counts = np.unique(keys, return_counts=True)
        for v, c in zip(vals.tolist(), counts.tolist()):
            q, e = divmod(v, n+1)
            out[k, canon(k, q), e] += c
    return out

@cache
def H(n, m):
    if n == 0:
        return np.array([[1]], dtype=object)
    h = np.zeros((n+1, n+1), dtype=object)  # row = x power, column = g power
    h[n, 0] = (-1)**n
    spread = {}
    for (k, q, e), w in transitions(n, m).items():
        if (k, q) not in spread:
            z = H(k, q)
            a = np.zeros((n+1, z.shape[1]), dtype=object)
            for j in range(n-k+1):
                a[j:j+z.shape[0], :] += z
            spread[k, q] = a * (-1)**(n-k+1)
        a = spread[k, q]
        h[:, e:e+a.shape[1]] += w*a
    assert not any(h[n, :]) and not any(h[:, n])
    z = h[:n, :n].copy()
    assert np.array_equal(z, z[::-1])
    return z

def gamma(n, m):
    h = H(n, canon(n, m))
    rows = []
    for i in range((n-1)//2+1):
        row = h[i].copy()
        for j, a in enumerate(rows):
            row -= comb(n-1-2*j, i-j)*a
        rows.append(row)
    return tuple(tuple(map(int, row)) for row in rows)

def value(a, z):
    v = 0
    for c in reversed(a):
        v = v*z+c
    return v

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def sturm(coeff):
    p = trim(list(coeff))
    if not p:
        raise ValueError("zero polynomial")
    seq = [p]
    q = [i*p[i] for i in range(1, len(p))]
    while q:
        seq.append(q)
        rem = p[:]
        while len(rem) >= len(q):
            a, b = rem[-1], q[-1]
            off = len(rem)-len(q)
            rem = [v*abs(b) for v in rem]
            for i, u in enumerate(q):
                rem[off+i] -= a*(1 if b > 0 else -1)*u
            trim(rem)
            if rem:
                d = gcd(*rem)
                rem = [v//d for v in rem]
        p, q = q, [-v for v in rem]
    def var(vals):
        s = [v > 0 for v in vals if v]
        return sum(a != b for a, b in zip(s, s[1:]))
    return (len(seq[0])-len(seq[-1]),
            var([p[-1]*(-1)**(len(p)-1) for p in seq]),
            var([p[0] for p in seq]), var([p[-1] for p in seq]))

g = sp.Symbol("g")
def parameter_polys(rows):
    e, d, c, b, a = [sp.Poly.from_list(list(reversed(row)), g, domain=sp.ZZ)
                      for row in rows]
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    disc = (4*I**3-J**2).exquo_ground(27)
    return a, e, disc

def seeds():
    import networkx as nx
    out = {}
    def add(name, m):
        out.setdefault(canon(9, m), []).append(name)
    for a in range(1, 5):
        base = graph(combinations(range(a), 2)) | graph(combinations(range(a, 9), 2))
        for s in range(a+1):
            add(("matching", a, 9-a, s), base | graph((i, a+i) for i in range(s)))
    for c in range(1, 8):
        for a in range(1, (9-c)//2+1):
            b = 9-a-c
            m = graph(combinations(range(c+a), 2))
            m |= graph(combinations(list(range(c))+list(range(c+a, 9)), 2))
            add(("overlap", a, b, c), m)
    atlas = nx.graph_atlas_g()
    for a in range(1, 9):
        base = graph((i, j) for i in range(a) for j in range(a, 9))
        if a <= 6:
            internal = {graph(F.edges) for F in atlas if len(F) == a}
        else:
            internal = {0, graph((i, i+1) for i in range(a-1)),
                        graph((i, (i+1)%a) for i in range(a)),
                        graph((0, i) for i in range(1, a)),
                        graph((i, i+1) for i in range(0, a-1, 2))}
            internal.update(graph(combinations(range(k), 2)) for k in range(2, a+1))
        for z in sorted(internal):
            add(("bipartite", a, 9-a, z), base | z)
    return out
'''
(work / "engine.py").write_text(engine)
exec(compile(engine, str(work / "engine.py"), "exec"))
import time, pickle
start = time.monotonic()
print("WORK", work, flush=True)

assert H(3, 7)[:, :].sum(axis=1).tolist() == [6, 18, 6]
assert H(4, 63).sum(axis=1).tolist() == [24, 154, 154, 24]
assert sturm([2, 5, 4, 1]) == (2, 2, 0, 0)  # (t+1)^2(t+2)
graphs = seeds()
print("distinct graphs scheduled", len(graphs), flush=True)
results = {}
outcomes = Counter()
unresolved = []
params = (1, 2, 3, 10, 100, 10**6)
for idx, (m, names) in enumerate(graphs.items()):
    rows = gamma(9, m)
    counts = tuple(sturm([value(row, z) for row in rows]) for z in params)
    a, e, D = parameter_polys(rows)
    def positive_on_axis(p):
        cs = p.all_coeffs()
        return p.LC() > 0 and all(v >= 0 for v in cs)
    pos = tuple(positive_on_axis(p) for p in (a, e, D))
    results[m] = (names, rows, counts, pos)
    outcomes[(pos, counts == ((4, 4, 0, 0),)*len(params))] += 1
    if not all(pos):
        unresolved.append((m, names[0], pos, D.degree()))
    if idx == 0 or names[0] == ("matching", 4, 5, 4):
        print("sample", names[0], "mask", m, "gamma(g=2)",
              [value(row, 2) for row in rows], "Sturm", counts[1],
              "degrees(LC,const,disc)", (a.degree(), e.degree(), D.degree()), flush=True)
    for z, count in zip(params, counts):
        if count[0] != count[1]-count[2]:
            print("CANDIDATE", m, names, z, count, rows, flush=True)
    if idx % 40 == 39:
        print("completed", idx+1, "seconds", round(time.monotonic()-start, 1), flush=True)
    if time.monotonic()-start > 235:
        break
with (work / "rank9.pkl").open("wb") as f:
    pickle.dump(results, f)
print("completed/scheduled", len(results), len(graphs), "outcomes", dict(outcomes))
print("unresolved parameter axes", len(unresolved), unresolved[:12])
print("H cache", H.cache_info(), "elapsed", round(time.monotonic()-start, 1))
```
