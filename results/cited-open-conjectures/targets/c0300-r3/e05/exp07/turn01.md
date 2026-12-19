```python
from collections import Counter
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Base vertices a_i=i, b_i=7+i. Lift vertex v+14*s is on sheet s.
tree = [(i, i+1) for i in range(6)] + [(i, 7+i) for i in range(7)]
chords = [(6, 0)] + [(7+i, 7+(i+2)%7) for i in range(7)]
edges = tree + chords
full = (1 << 14) - 1

def signing(k):
    return [0]*13 + [(k >> j) & 1 for j in range(8)]

def lift(k):
    G = nx.Graph()
    for (u, v), t in zip(edges, signing(k)):
        for s in (0, 1):
            G.add_edge(u+14*s, v+14*(s ^ t))
    return G

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def integerize(xs):
    fs = [Fraction(float(x)).limit_denominator(10**6) for x in xs]
    d = lcm(*(x.denominator for x in fs))
    return [int(x*d) for x in fs], d

adj = [0]*14
for u, v in edges:
    adj[u] |= 1 << v
    adj[v] |= 1 << u
nb = [0]*(full+1)
ind = [True]*(full+1)
for m in range(1, full+1):
    b = m & -m
    j = b.bit_length()-1
    nb[m] = nb[m ^ b] | adj[j]
    ind[m] = ind[m ^ b] and not (adj[j] & (m ^ b))

def screen(k, G):
    parity = [[] for _ in adj]
    for (u, v), t in zip(edges, signing(k)):
        parity[u].append((v, 1 ^ t))
        parity[v].append((u, 1 ^ t))
    feasible, rows, witnesses = [], [], []
    for S in range(full+1):
        col = {}
        ok = True
        for u in bits(S):
            if u in col:
                continue
            col[u] = 0
            stack = [u]
            while stack and ok:
                x = stack.pop()
                for y, t in parity[x]:
                    if not (S >> y) & 1:
                        continue
                    z = col[x] ^ t
                    if y in col:
                        if col[y] != z:
                            ok = False
                            break
                    else:
                        col[y] = z
                        stack.append(y)
            if not ok:
                break
        if not ok:
            continue
        singles = sum(1 << (u+14*s) for u, s in col.items())
        free = full & ~(S | nb[S])
        D = free
        while True:
            if ind[D]:
                feasible.append((S, D))
                # With nonnegative weights, omit rows dominated by doubling
                # an isolated singleton or adding a further doubled vertex.
                if not (S & ~nb[S]) and not (free & ~(D | nb[D])):
                    rows.append([((S >> v) & 1) + 2*((D >> v) & 1)
                                 for v in range(14)])
                    witnesses.append(singles | D | (D << 14))
            if not D:
                break
            D = (D-1) & free
    A = np.asarray(rows, dtype=np.int8)
    lp = linprog(-np.ones(14), A_ub=A, b_ub=np.ones(len(A)),
                 bounds=(0, None), method="highs-ds")
    assert lp.success, lp.message
    W, _ = integerize(lp.x)
    assert min(W) >= 0 and sum(W) > 0
    sums = [0]*(full+1)
    for m in range(1, full+1):
        b = m & -m
        sums[m] = sums[m ^ b] + W[b.bit_length()-1]
    M = max(sums[S] + 2*sums[D] for S, D in feasible)
    alpha = max(S.bit_count() + 2*D.bit_count() for S, D in feasible)
    active = np.flatnonzero(-lp.ineqlin.marginals > 1e-10)
    C, _ = integerize(-lp.ineqlin.marginals[active])
    assert min(C) > 0
    cover = [0]*28
    cert = []
    for i, c in zip(active, C):
        m = witnesses[i]
        flipped = ((m & full) << 14) | (m >> 14)
        for h in (m, flipped):
            assert all(not ((h >> u) & (h >> v) & 1) for u, v in G.edges())
            for u in bits(h):
                cover[u] += c
        cert.append((m, c))
    q = Fraction(2*sum(W), M)
    assert Fraction(2*sum(C), min(cover)) == q
    print("signing", k, "occupancies", len(feasible), "alpha", alpha,
          "normalized_max", Fraction(M, sum(W)), "chi_f", q,
          "base_integer_weights", W, "integer_max", M,
          "distribution_(mask,multiplicity)_plus_sheet_flips", cert, flush=True)
    return q

# In the mod-7 projection of GP(14,2), precisely the wraparound
# outer edge and the last two inner chords exchange sheets.
control_k = 1 | (1 << 6) | (1 << 7)
control = lift(control_k)
assert nx.check_planarity(control)[0]
planar, skipped, results = [], [], Counter()
for k in range(256):
    G = lift(k)
    if not nx.check_planarity(G)[0]:
        continue
    planar.append(k)
    assert len(G) == 28 and set(dict(G.degree()).values()) == {3}
    assert not any(nx.triangles(G).values())
    if nx.is_isomorphic(G, control):
        skipped.append(k)
    else:
        results[screen(k, G)] += 1
print("planar_signings", planar, "GP(14,2)_control_signings", skipped,
      "other_exact_chi_f_histogram", {str(q): n for q, n in sorted(results.items())})
```
