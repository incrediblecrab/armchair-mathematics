```python
from collections import Counter, defaultdict
from fractions import Fraction
import networkx as nx
import sympy as sp

S = 10000  # All printed interval endpoints are integers in units of 1/S.

def complete(n):
    parents = ([0]*3 + [u for u in range(1, n) for _ in range(2)])[:n-1]
    return nx.Graph((u, v) for v, u in enumerate(parents, 1))

def caterpillar(m, j):
    G = nx.path_graph(range(1, m+1))
    v = m+1
    for u in range(1, m+1):
        for _ in range(1 + int(u in (1, m)) - int(u == j)):
            G.add_edge(u, v)
            v += 1
    return G

def quotient(G, n):
    assert len(G) == n and nx.is_tree(G) and max(dict(G.degree()).values()) == 3
    D = dict(nx.all_pairs_shortest_path_length(G))
    cells, leaves = [], defaultdict(list)
    for u in G:
        if G.degree(u) == 1:
            leaves[next(iter(G[u]))].append(u)
        else:
            cells.append([u])
    cells.extend(leaves.values())
    def row(u):
        return [sum(D[u][v] for v in B) for B in cells]
    Q = [row(A[0]) for A in cells]
    assert all(row(u) == r for A, r in zip(cells, Q) for u in A)
    return Q, list(map(len, cells)), sum(sum(r.values()) for r in D.values())//2

def sturm_above(Q, s, p):
    # Jacobi's Sturm count: sign changes of the leading principal determinants
    # of diag(s)(p I - S Q) count quotient eigenvalues strictly above p/S.
    # Odd p and even S ensure p/S is not a rational eigenvalue of any
    # integer leading submatrix of Q: a rational eigenvalue must be integral.
    assert p % 2
    d = len(s)
    A = [[s[i]*((p if i == j else 0) - S*Q[i][j])
          for j in range(d)] for i in range(d)]
    prev, changes = 1, 0
    for k in range(d):
        r = A[k]
        lead = r[k]
        assert lead != 0
        changes += (lead < 0) != (prev < 0)
        for i in range(k+1, d):
            a, b = A[i], r[i]
            for j in range(i, d):
                a[j] = (lead*a[j] - b*r[j]) // prev
        prev = lead
    return changes

def isolate(Q, s):
    v = [1]*len(s)
    for _ in range(256):
        w = [sum(a*b for a, b in zip(row, v)) for row in Q]
        floors = [S*y//x for x, y in zip(v, w)]
        l, h = min(floors), max(floors)
        if h-l <= 1:
            a, b = l-1-(l % 2), h+1+(h % 2)
            assert sturm_above(Q, s, a) == 1 and sturm_above(Q, s, b) == 0
            return a, b
        v = w
    raise ArithmeticError("failed to isolate Perron root")

def charpoly(Q):
    return sp.Poly.from_list(sp.Matrix(Q).charpoly().all_coeffs(), sp.Symbol("x"))

counts = Counter()
gaps, small, trends = [], [], []
for m in range(2, 30):
    n = 2*m+1
    C, sc, _ = quotient(complete(n), n)
    ca, cb = isolate(C, sc)
    row = []
    for j in range(1, (m+1)//2+1):
        T, st, W = quotient(caterpillar(m, j), n)
        assert 3*W == m*(2*m*m+9*m+1) + 6*(j-1)*(m-j)
        ta, tb = isolate(T, st)
        if cb <= ta:
            cmp = "T>C"
        elif tb <= ca:
            cmp = "T<C"
        else:
            g = sp.gcd(charpoly(T), charpoly(C))
            lo, hi = sp.Rational(max(ca,ta), S), sp.Rational(min(cb,tb), S)
            if g.count_roots(lo, hi) != 1:
                raise ArithmeticError(("refine overlapping intervals", m, j, lo, hi))
            cmp = "T=C"
        if m < 5:
            small.append((m, j, cmp))
        else:
            counts[cmp] += 1
            gaps.append((ta-cb, tb-ca, m, j, (ca, cb), (ta, tb)))
        row.append((ta, tb))
        if cmp == "T<C":
            print("COUNTEREXAMPLE:", m, j, (ca, cb), (ta, tb), flush=True)
    trends.append(all(a[1] <= b[0] for a, b in zip(row, row[1:])))
    if m in (5, 6, 10, 20, 29):
        print("m, C interval, T endpoint-deletion interval, T central-deletion interval:",
              m, (ca,cb), row[0], row[-1], flush=True)

gaps.sort()
print("5..29 counts:", dict(counts), "total:", sum(counts.values()))
print("Two smallest gap lower bounds (gap_lo,gap_hi,m,j,C,T):", gaps[:2])
print("Strict increase toward central deletion at every tested m:", all(trends))
print("Additional admissible small cases:", small)
```
