```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb
import networkx as nx
import sympy as sp

t = sp.Symbol("t")

@cache
def partitions(mask):
    if not mask:
        return ((),)
    v = mask & -mask
    rem = mask ^ v
    out = []
    s = rem
    while True:
        out.extend((s | v,) + p for p in partitions(rem ^ s))
        if not s:
            return tuple(out)
        s = (s - 1) & rem

def adjacency(g):
    return tuple(sum(1 << j for j in g[i]) for i in range(len(g)))

@cache
def augmented(a):
    # F* = B^{-1} on the graphic lattice. Each upper interval is the
    # graphic lattice of the simple graph on the connected partition blocks.
    n = len(a)
    if n <= 1:
        return (1,)
    full = (1 << n) - 1
    nb = [0] * (full + 1)
    connected = {0}
    for s in range(1, full + 1):
        v = s & -s
        nb[s] = nb[s ^ v] | a[v.bit_length() - 1]
        q = v
        while True:
            new = q | (nb[q] & s)
            if new == q:
                break
            q = new
        if q == s:
            connected.add(s)
    assert full in connected
    by_minor = Counter()
    for p in partitions(full):
        if len(p) == n or not all(b in connected for b in p):
            continue
        quotient = tuple(sum(1 << j for j, c in enumerate(p)
                             if c != b and nb[b] & c) for b in p)
        by_minor[quotient] += 1
    h = [0] * n
    for q, count in by_minor.items():
        d = n - len(q)
        factor = count if d % 2 else -count
        for i, c in enumerate(augmented(q)):
            for j in range(d + 1):
                h[i + j] += factor * c
    assert h == h[::-1]
    return tuple(h)

def gamma(h):
    r = len(h) - 1
    g = []
    for i in range(r // 2 + 1):
        g.append(h[i] - sum(c * comb(r - 2*j, i-j) for j, c in enumerate(g)))
    return tuple(g)

def variations(s):
    s = [a for a in s if a]
    return sum(a != b for a, b in zip(s, s[1:]))

@cache
def certificate(g):
    p = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    sf = p.sqf_part()
    seq = sf.sturm()
    sminus = tuple(int(sp.sign(q.LC())) * (-1)**q.degree() for q in seq)
    szero = tuple(int(sp.sign(q.eval(0))) for q in seq)
    return p.degree(), sf.degree(), variations(sminus), variations(szero), p.eval(0) != 0

rows = defaultdict(list)
bad, multiple = [], []
for k, D in enumerate(nx.graph_atlas_g()):
    if not len(D) or not nx.is_connected(D):
        continue
    L = gamma(augmented(adjacency(D)))
    d, ds, vl, vr, nonzero = cert = certificate(L)
    rows[len(D)].append((k, L, cert))
    if not nonzero or vl - vr != ds:
        bad.append((k, tuple(D.edges()), L, cert))
    if d != ds or d != (len(D)-1)//2:
        multiple.append((k, tuple(D.edges()), L, cert))
print("atlas n / connected / distinct L / (degree,squarefree degree,V(-inf),V(0),nonzero constant): counts")
for n, row in sorted(rows.items()):
    print(n, len(row), len({L for _, L, _ in row}), dict(Counter(c for _, _, c in row)))
print("failed:", len(bad), bad[:10])
print("repeated or degree drop:", len(multiple), multiple[:10])
candidates = [(Fraction(4*L[i-1]*L[i+1], L[i]**2), k, i, L)
              for row in rows.values() for k, L, _ in row for i in range(1, len(L)-1) if L[i]]
print("largest adjacent collision proxy (not a root certificate):", max(candidates))
```
