```python
from itertools import combinations
from math import comb
import networkx as nx
import sympy as sp

# Sum the two hub coordinates symbolically, independently of the matching formula.
# u,v are positive leaf masses on common and exclusive leaves. After paying
# the leaf l1 norm, k is the remaining dilation budget.
t, k, u, v, N, b = sp.symbols("t k u v N b")
D = 1 - t
G = 1 / D
eta = t / D
moments = [G]
for _ in range(2):
    moments.append(t * sp.diff(moments[-1], t))

def kseries(poly):
    return sum(c * moments[i] for (i,), c in sp.Poly(poly, k).terms())

# For nonnegative hubs A,B: A+B <= k+u+v, B <= k+u.
# A strictly negative hub pays its magnitude and has positive part zero.
pp = ((k+u+v+2)*(k+u+v+1) - v*(v+1))/2
hub = (kseries(pp) + eta*(kseries(k+u+1) + kseries(k+u+v+1))
       + eta**2 * G)
simple = ((1+t)**2/D**3 + ((1+t)*(u+v)+t*u)/D**2
          + (u*(u+1)/2+u*v)/D)
assert sp.cancel(hub-simple) == 0

# Normalize the one-leaf weights t^|x| to total one. M1 and M2 are
# the resulting moments of p=max(x,0) and binom(p+1,2).
leaf = (1+t)/D
M1 = moments[1]/leaf
M2 = (moments[2]+moments[1])/(2*leaf)
gap = b*(N-b) + b*(b-1)/2
E_over_leafN = ((1+t)**2/D**3 + ((1+t)*N+t*b)*M1/D**2
                + (b*M2+gap*M1**2)/D)
# h*/(1+t)^N = D^3 E_over_leafN since d=N+2.
residual = sp.cancel(D**3*E_over_leafN
                     - ((1+t)**2+(N+b)*t+gap*t**2/(1+t)**2))
assert residual == 0
print("all-size Ehrhart-to-gamma identity residual:", residual)

def det(a):
    a = [row[:] for row in a]
    n, sign, prev = len(a), 1, 1
    for j in range(n-1):
        p = next((i for i in range(j, n) if a[i][j]), None)
        if p is None:
            return 0
        if p != j:
            a[p], a[j] = a[j], a[p]
            sign = -sign
        pivot = a[j][j]
        for i in range(j+1, n):
            m = a[i][j]
            for l in range(j+1, n):
                a[i][l] = (pivot*a[i][l]-m*a[j][l])//prev
        prev = pivot
    return sign*a[-1][-1]

def triangulation(n, small):
    d, W = n+2, 4*(n+1)
    points, heights, sparse, board, neg = [], [], [], {}, []
    def add(entries, correction):
        p = [0]*d
        for i, x in entries:
            p[i] = x
        points.append(p)
        sparse.append(entries)
        heights.append(W*len(entries)+correction)
        return len(points)-1

    # Row 0 = small hub, row 1 = universal hub, row 2 = dummy.
    # Column 0 = dummy, columns 1..small are common neighbors.
    for r in range(3):
        for j in range(n+1):
            if r == 0 and j > small:
                continue
            entries = ([(r, 1)] if r < 2 else []) + ([(j+1, 1)] if j else [])
            board[r,j] = add(entries, -r*j)
    for i in range(d):
        neg.append(add([(i,-1)], 0))

    graph = nx.Graph()
    graph.add_nodes_from(range(len(points)))
    facets = set()
    for mask in range(1 << d):
        positive = lambda i: (mask >> i) & 1
        rows = [r for r in (0,1) if positive(r)] + [2]
        cols = [0] + [j for j in range(1,n+1) if positive(j+1)]
        apices = [neg[i] for i in range(d) if not positive(i)]
        def paths(i, j, prefix):
            cell = rows[i], cols[j]
            if cell not in board:
                return
            path = prefix + [cell]
            if i+1 == len(rows) and j+1 == len(cols):
                yield path
            if i+1 < len(rows):
                yield from paths(i+1, j, path)
            if j+1 < len(cols):
                yield from paths(i, j+1, path)

        for path in paths(0, 0, []):
            ids = [board[cell] for cell in path] + apices
            simplex = frozenset(ids)
            base = points[ids[0]]
            assert abs(det([[x-y for x,y in zip(points[i], base)]
                            for i in ids[1:]])) == 1

            # Exact affine interpolant for the integral lifting. Verify
            # strict separation from EVERY configuration point off the simplex.
            alpha, beta = {rows[0]: 0}, {0: 0}
            for r,j in path[1:]:
                if r in alpha:
                    beta[j] = -r*j-alpha[r]
                else:
                    alpha[r] = -r*j-beta[j]
            c = alpha[2]
            linear = [-W+c]*d
            for r in rows[:-1]:
                linear[r] = W+alpha[r]-c
            for j in cols[1:]:
                linear[j+1] = W+beta[j]
            slack = [h-c-sum(linear[i]*x for i,x in e)
                     for h,e in zip(heights, sparse)]
            assert min(slack) == 0
            assert frozenset(i for i,s in enumerate(slack) if s == 0) == simplex
            assert simplex not in facets
            facets.add(simplex)
            graph.add_edges_from(combinations(ids, 2))

    # Lower simplices have disjoint interiors. Their total determinant volume
    # must exhaust h*(1); maximal cliques must be precisely the maximal faces.
    q, g2 = n+small, n*small-comb(small+1, 2)
    vol = 2**d + q*2**(d-2) + (g2*2**(d-4) if d >= 4 else 0)
    assert len(facets) == vol
    assert {frozenset(c) for c in nx.find_cliques(graph)} == facets
    m = comb(len(points), 2)-graph.number_of_edges()
    m0 = d+3*q+comb(q, 2)
    assert m0-m == g2
    return len(points), len(facets), m, m0

total = cases = 0
for n in range(7):
    for small in range(n+1):
        result = triangulation(n, small)
        total += result[1]
        cases += 1
        if (n,small) in {(2,0),(4,3),(6,0),(6,1),(6,6)}:
            print((n,small), "points, unit lower facets, m, m0:", result)
print("exact regular/unimodular/flag certificates:", cases, "total facets:", total)
```
