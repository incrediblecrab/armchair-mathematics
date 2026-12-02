```python
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import comb
import networkx as nx
import sympy as sp

t = sp.symbols("t")
pairs = ((0, 1), (1, 2), (2, 0))
types = (3, 6, 5, 7)  # ab, bc, ca, abc; empty leaves are implicit
zero = (0, 0, 0, 0)

@cache
def subhist(h):
    # Coefficients count choices for individually labeled leaves of a fixed parent.
    if h == zero:
        return {zero: 1}
    i = next(i for i, n in enumerate(h) if n)
    smaller = list(h)
    smaller[i] -= 1
    out = defaultdict(int)
    for child, w in subhist(tuple(smaller)).items():
        out[child] += w  # this leaf becomes empty
        for a, mask in enumerate(types):
            if mask & types[i] == mask:
                u = list(child)
                u[a] += 1
                out[tuple(u)] += w
    assert sum(out.values()) == 2**sum(h[:3]) * 5**h[3]
    return dict(out)

def flat_coranks(m):
    ranks = {}
    for word in combinations_with_replacement((0,) + types, m):
        h = tuple(word.count(a) for a in types)
        base = nx.Graph()
        base.add_nodes_from(range(m + 3))  # includes all isolated vertices
        base.add_edges_from((3+i, a) for i, mask in enumerate(word)
                            for a in range(3) if mask & (1 << a))
        for b in range(8):
            g = base.copy()
            g.add_edges_from(e for i, e in enumerate(pairs) if b & (1 << i))
            if next(nx.bridges(g), None) is None:
                ranks[h, b] = g.number_of_edges() - (m + 3) + nx.number_connected_components(g)
    return ranks

def chow_column(m):
    ranks = flat_coranks(m)
    H = {}
    for state, n in sorted(ranks.items(), key=lambda item: item[1]):
        h, b = state
        if n == 0:
            assert state == (zero, 0)
            H[state] = (1,)
            continue
        sums = {}
        for u, weight in subhist(h).items():
            c = b
            while True:
                w = (u, c)
                if w in ranks and w != state:
                    k = n - ranks[w]
                    assert k > 0
                    if k not in sums:
                        sums[k] = [0] * (n-k+1)
                    a = sums[k]
                    for i, v in enumerate(H[w]):
                        a[i] += weight * v
                if c == 0:
                    break
                c = (c-1) & b

        # Props. 4.6-4.7: solve (F*)^{-1} H* = (zeta^rev)^sgn
        # on the top column. Its right-hand side at this state is (-x)^n.
        p = [0]*n + [(-1)**n]
        for k, a in sums.items():
            sign = -((-1)**k)
            running = 0
            for i in range(n+1):
                if i < len(a):
                    running += a[i]
                if 0 <= i-k-1 < len(a):
                    running -= a[i-k-1]
                p[i] += sign * running
        assert p.pop() == 0 and p == p[::-1] and p[0] > 0
        H[state] = tuple(p)
    return ranks, H

def variations(signs):
    s = [i for i in signs if i]
    return sum(a != b for a, b in zip(s, s[1:]))

def certify(p):
    d = len(p)-1
    residual = list(p)
    gamma = []
    for i in range(d//2+1):
        a = residual[i]
        gamma.append(a)
        for k in range(d-2*i+1):
            residual[i+k] -= a*comb(d-2*i, k)
    assert not any(residual)
    g = sp.Poly.from_list(gamma[::-1], t, domain=sp.QQ)
    q = g.sqf_part()
    assert q.eval(0) != 0
    seq = q.sturm()
    left = variations([int(sp.sign(s.LC()))*(-1)**int(s.degree()) for s in seq])
    right = variations([int(sp.sign(s.eval(0))) for s in seq])
    return gamma, g.degree(), q.degree(), left, right

for m in range(4, 8):
    ranks, H = chow_column(m)
    for j in range(4):
        # The upper interval at this retained graph consists exactly of
        # its bridgeless spanning subgraphs, with the same corank function.
        state = ((0, 0, 0, m), (1 << j)-1)
        r = ranks[state]
        assert r == 2*m+j-2
        p = H[state]
        gamma, deg, sqdeg, left, right = certify(p)
        print(f"m={m} j={j} rank={r} gamma={gamma} deg={deg} "
              f"sqfree_deg={sqdeg} V(-inf)={left} V(0)={right} "
              f"negative={left-right}", flush=True)
        if left-right != sqdeg:
            print("DEFICIT: H* coefficients, ascending:", p, flush=True)
```
