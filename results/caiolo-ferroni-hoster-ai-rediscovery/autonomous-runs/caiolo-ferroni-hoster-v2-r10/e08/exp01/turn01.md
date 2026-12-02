```python
from itertools import combinations
from collections import Counter
import networkx as nx
import signal

edges = list(combinations(range(4), 2))
gr = {}
for m in range(64):
    comp = list(range(4))
    for i, (v, w) in enumerate(edges):
        if m >> i & 1:
            p, q = comp[v], comp[w]
            comp = [p if z == q else z for z in comp]
    closed = sum(1 << i for i, (v, w) in enumerate(edges) if comp[v] == comp[w])
    if closed == m:
        gr[m] = 4 - len(set(comp))
rr = {g | (b << 6): k + b.bit_count() for g, k in gr.items() for b in range(16)}
assert len(rr) == 240 and Counter(rr.values())[5] == 40
cand = [(m, u) for m in sorted(rr) for u in range(3)
        if rr[m] + u >= 6 and (m, u) != (1023, 2)]

def gamma(f):
    b = f[:]
    for i in range(5):
        for j in range(32):
            if j >> i & 1:
                b[j] -= b[j ^ (1 << i)]
    return tuple(sum(b[31 ^ s] for s in range(16)
                     if s.bit_count() == k and not (s & (s << 1))) for k in range(3))

def compute(a):
    full = (1 << a) - 1
    U = [(0, 0), (full, 2)] + [(1 << j, 1) for j in range(a)]
    levels = [[] for _ in range(6)]
    for m in rr:
        for v, u in U:
            k = rr[m] + u
            if 1 <= k <= 5:
                levels[k].append(m | (v << 10))
    ends = {}
    for k in range(1, 5):
        bit = 1 << (k-1)
        for h in levels[k]:
            d = {bit: 1}
            for j in range(1, k):
                for l in levels[j]:
                    if l & h == l:
                        for s, n in ends[l].items():
                            d[s | bit] = d.get(s | bit, 0) + n
            ends[h] = d
    def prefix(h):
        f = [1] + [0]*15
        for l, d in ends.items():
            if l & h == l:
                for s, n in d.items():
                    f[s] += n
        return f
    old = {l: gamma([0]*16 + prefix(l)) for l in levels[5]}
    top = 1023 | (full << 10)
    lo = gamma(prefix(top) + [0]*16)
    base = tuple(lo[i] + sum(v[i] for v in old.values()) for i in range(3))
    delta = {}
    for m, u in cand:
        h = m | ((0, 1, full)[u] << 10)
        new = gamma([0]*16 + prefix(h))
        covered = [v for l, v in old.items() if l & h == l]
        delta[m, u] = tuple(new[i] - sum(v[i] for v in covered) for i in range(3))
    return base, delta

B, D = compute(3)
B4, D4 = compute(4)
B5, D5 = compute(5)
sub = lambda x, y: tuple(i-j for i,j in zip(x,y))
S = sub(B4, B)
L = {v: sub(D4[v], D[v]) for v in cand}
assert sub(B5, B4) == S and all(sub(D5[v], D4[v]) == L[v] for v in cand)
probe = lambda g: -4*g[0] + 2*g[1] - g[2]
print("base gamma at 3, slope:", B, S, "probe:", probe(B), probe(S))
def typ(v):
    m,u = v
    return ((m & 63).bit_count(), (m >> 6).bit_count(), u)
types = sorted(set(map(typ, cand)))
print("type=(K4 edge count, free count, U rank); multiplicity, gamma correction at 3, slope, probe weights")
for t in types:
    vs = [v for v in cand if typ(v) == t]
    assert len({(D[v],L[v]) for v in vs}) == 1
    v = vs[0]
    print(t, len(vs), D[v], L[v], probe(D[v]), probe(L[v]))
def compatible(v,w):
    m,u = v
    n,p = w
    return rr[m & n] + (0 if u == p == 1 else min(u,p)) <= 4

class TimeLimit(Exception):
    pass
def stop(*args):
    raise TimeLimit
signal.signal(signal.SIGALRM, stop)
for name,base,weights in [('at 3', probe(B), D), ('slope', probe(S), L)]:
    A = nx.Graph()
    for v in cand:
        cost = -probe(weights[v])
        if cost > 0:
            A.add_node(v, weight=cost)
    A.add_edges_from((v,w) for v,w in combinations(list(A),2) if compatible(v,w))
    print(name, "profitable candidates", len(A), flush=True)
    signal.alarm(40)
    try:
        vs, cost = nx.algorithms.clique.max_weight_clique(A, weight='weight')
        print(name, "exact relaxed minimum", base-cost, "witness", sorted(vs), flush=True)
    except TimeLimit:
        print(name, "clique search not completed", flush=True)
    finally:
        signal.alarm(0)
```
