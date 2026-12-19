```python
from fractions import Fraction
from math import comb, lcm

def tree(m, uniform):
    segments = [(0, 1, m), (1, 2, m), (0, 3, m), (0, 4, m+1),
                (1, 5, m+2), (2, 6, m+2), (2, 7, m+2)]
    adj = [[] for _ in range(8)]
    for a, b, length in segments:
        for _ in range((m+1 if uniform else length) - 1):
            v = len(adj)
            adj.append([a])
            adj[a].append(v)
            a = v
        adj[a].append(b)
        adj[b].append(a)
    assert len(adj) == 7*m+8
    return adj

def muladd(out, a, b):
    for i, x in enumerate(a[:len(out)]):
        if x:
            for j in range(min(len(b), len(out)-i)):
                out[i+j] += x*b[j]

def G(adj, D, L):
    # Compute G(L*v) through degree D using edge inclusion-exclusion.
    # A closed k-vertex component contributes (-L*v)^(k-1) * L*v/(1-(1-L*v)^k).
    weight = {}
    for k in range(1, D+2):
        c = [0]*(D+1)
        c[k-1] = (-L)**(k-1)//k
        den = [(-L)**i * comb(k, i+1)//k for i in range(k)]
        for t in range(k, D+1):
            c[t] = -sum(den[i]*c[t-i] for i in range(1, min(k-1, t-k+1)+1))
        weight[k] = c

    def visit(v, parent):
        opened = {1: [1]}
        for w in adj[v]:
            if w == parent:
                continue
            child, closed = visit(w, v)
            nxt = {}
            # j=0 cuts the connecting edge; j>0 merges the two open components.
            for j, b in [(0, closed), *child.items()]:
                for k, a in opened.items():
                    h = k+j
                    if h <= D+1:
                        if h not in nxt:
                            nxt[h] = [0]*(D+2-h)
                        muladd(nxt[h], a, b)
            opened = nxt
        closed = [0]*(D+1)
        for k, a in opened.items():
            muladd(closed, a, weight[k])
        return opened, closed

    return [Fraction(a, L**i) for i, a in enumerate(visit(1, -1)[1])]

def R(adj, D):
    # 2^(n-1) R(x) sums x^(sum h) with factor 2 per equal-endpoint edge.
    def visit(v, parent):
        rows = [[int(i == h) for i in range(D+1)] for h in range(D+1)]
        for w in adj[v]:
            if w == parent:
                continue
            child, total = visit(w, v)
            for h in range(D+1):
                factor = [a+b for a, b in zip(total, child[h])]
                out = [0]*(D+1)
                muladd(out, rows[h], factor)
                rows[h] = out
        return rows, list(map(sum, zip(*rows)))
    return [Fraction(x, 2**(len(adj)-1)) for x in visit(1, -1)[1]]

def first_delta(a, b):
    return next(((i, x-y) for i, (x, y) in enumerate(zip(a, b)) if x != y), None)

print("m n | first (degree, T-T') in G | predicted match | first in R through m+2")
for m in [*range(1, 17), 20, 24]:
    D = m+2
    L = lcm(*range(1, D+2))
    t, tp = tree(m, False), tree(m, True)
    gap = first_delta(G(t, D, L), G(tp, D, L))
    # Independent extraction of [z^D](1+z/log(1-z)).
    g = [Fraction(0)]
    for s in range(1, D+1):
        g.append(Fraction(1, s+1) - sum(g[j]/(s-j+1) for j in range(1, s)))
    rgap = first_delta(R(t, D), R(tp, D))
    print(m, len(t), gap, gap == (D, (-1)**D*g[D]), rgap, flush=True)
```
