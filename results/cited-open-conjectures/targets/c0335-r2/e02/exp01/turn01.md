```python
from collections import Counter
import networkx as nx
import sympy as sp

S = 10**8

def cells(h, ell):
    # Number peripheral leaves from 0, consecutively. Leaf 0 and leaf
    # 2^(h-1-ell) have their last common ancestor at depth ell.
    states = [(0, (0, 1 << (h - 1 - ell)))]
    parent, mult, pop = [-1], [1], [1]
    for i, (depth, holes) in enumerate(states):
        if depth == h:
            assert not holes
            continue
        width = 1 << (h - depth - 1)
        groups = Counter()
        for j in range(3 if depth == 0 else 2):
            sub = tuple(a - j*width for a in holes if a//width == j)
            if depth + 1 < h or not sub:
                groups[sub] += 1
        for sub, m in groups.items():
            states.append((depth + 1, sub))
            parent.append(i)
            mult.append(m)
            pop.append(pop[i]*m)
    degree = [0] + [1]*(len(pop)-1)
    for i in range(1, len(pop)):
        degree[parent[i]] += mult[i]
    assert sum(pop) == 3*(1 << h)-4 and max(degree) == 3
    assert sum(w for w, d in zip(pop, degree) if d == 2) == (0 if ell == h-1 else 2)
    return parent, mult, pop

def radius_bounds(h, ell):
    N = 3*(1 << h)-2
    Q = S*N
    p, m, w = cells(h, ell)
    size = len(p)
    x = [1]*size
    bits = 2*h + 80
    for k in range(2*h + 140):
        # s[i] is the subtree mass at ONE vertex of cell i.
        s = x.copy()
        for i in range(size-1, 0, -1):
            s[p[i]] += m[i]*s[i]
        total = s[0]
        y = [0]*size
        y[0] = sum(w[i]*s[i] for i in range(1, size))
        for i in range(1, size):
            y[i] = y[p[i]] + total - 2*s[i]
        # y = D x exactly. The certificate uses x before any rounding.
        if k % 4 == 0:
            L = min(Q*b//a for a, b in zip(x, y))
            U = max((Q*b+a-1)//a for a, b in zip(x, y))
            if U-L <= 3:
                return L, U, k
        x = [(b << bits)//y[0] for b in y]
        assert min(x) > 0
    raise ArithmeticError(("bounds did not converge", h, ell, U-L))

def full_D(h, ell):
    N = 3*(1 << h)-2
    first = 3*(1 << (h-1))-2
    F = nx.Graph()
    F.add_edges_from((0 if v <= 3 else (v-2)//2, v) for v in range(1, N))
    F.remove_nodes_from([first, first + (1 << (h-1-ell))])
    vs = sorted(F)
    dist = dict(nx.all_pairs_shortest_path_length(F))
    return sp.Matrix([[dist[u][v] for v in vs] for u in vs])

count = 0
ordered = 0
max_k = 0
print("Endpoints below are integers enclosing 10^8*N*(rho(T)-rho(C))/(h-1-ell).")
for h in [*range(2, 21), 24, 32, 48, 64, 96, 128, 256]:
    N = 3*(1 << h)-2
    Q = S*N
    C = radius_bounds(h, h-1)
    prev = C
    max_k = max(max_k, C[2])
    sample = []
    ells = (list(range(h-2, -1, -1)) if h <= 64
            else sorted({h-2, h-3, h//2, 0}, reverse=True))
    for ell in ells:
        T = radius_bounds(h, ell)
        max_k = max(max_k, T[2])
        d = h-1-ell
        lo, hi = T[0]-C[1], T[1]-C[0]
        if lo <= 0 or T[0] <= prev[1]:
            print("NONSEPARATION", h, ell, "C", C, "T", T, "previous", prev, flush=True)
        count += 1
        ordered += int(T[0] > prev[1])
        prev = T
        if ell in {h-2, 0}:
            sample.append((ell, lo//d, (hi+d-1)//d))
        if (h, ell) == (3, 1):
            # Independent, uncompressed certificate at a small rational separator.
            for b in range(1, 1000):
                a = b*C[1]//Q + 1
                if a*Q < b*T[0]:
                    break
            else:
                raise ArithmeticError("no small separator")
            vals = []
            for j in (h-1, ell):
                D = full_D(h, j)
                vals.append((a*sp.eye(D.rows)-b*D).det(method="domain-ge"))
            print("h=3 cousins: separator a/b =", (a, b),
                  "det(aI-bD) for C,T =", vals, flush=True)
            assert vals[0] > 0 > vals[1]
    if h in {2, 3, 4, 8, 16, 24, 32, 48, 64, 96, 128, 256}:
        print("h =", h, "(ell, lower, upper) =", sample, flush=True)
print("rivals tested =", count, "strict increases away from siblings =", ordered,
      "largest certificate iteration =", max_k)
```
