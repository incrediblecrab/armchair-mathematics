```python
from fractions import Fraction
from itertools import product
from math import isqrt
import networkx as nx

S = 10**14                 # scale of quadratic coefficients
Q = 10**9                  # scale of reported spectral bounds
K = 4096                   # scale of interval endpoints
NB = 32
def ceildiv(a, b):
    return -((-a) // b)

def radius_bounds(G):
    D = [list(dict(sorted(nx.single_source_shortest_path_length(G, i).items())).values())
         for i in range(len(G))]
    x = [1] * len(G)
    for _ in range(32):
        x = [sum(a*b for a, b in zip(row, x)) for row in D]
    y = [sum(a*b for a, b in zip(row, x)) for row in D]
    return min(Q*b//a for a, b in zip(x, y)), max(ceildiv(Q*b, a) for a, b in zip(x, y))

def experiment(n):
    C = nx.Graph()
    C.add_edges_from((max(0, (v-2)//2), v) for v in range(1, n))
    lo, hi = radius_bounds(C)
    qbar = hi + Q//1000
    s = 2*S*Q//qbar        # s/S <= 2/(rho(C)+0.001)
    # A possible rival with rho <= qbar/Q contains a diametral path.
    # Its mean distance row sum is d(d+2)/3, so d <= U.
    U = isqrt(1 + ceildiv(3*qbar, Q))
    print("ORDER", n, "rho(C) bounds /", Q, (lo, hi),
          "test qbar numerator", qbar, "s numerator /", S, s, "domain", (0, U), flush=True)

    # Root C at its unique centroid. Keep each of its rooted subtree
    # types separate from nonmatching types, even when it is dominated.
    spec = {}
    def read(v, p):
        sizes = tuple(sorted(read(w, v) for w in C[v] if w != p))
        z = 1 + sum(sizes)
        assert spec.setdefault(z, sizes) == sizes
        return z
    assert read(0, -1) == n and max(spec[n]) <= n//2

    A, B, E, children, canonical = [], [], [], [], []
    bins = {}
    def store(a, b, e, kids, can):
        t = len(A)
        A.append(a); B.append(b); E.append(e)
        children.append(kids); canonical.append(can)
        return t

    # Return a superset of the upper-envelope pieces in each closed bin.
    # All comparisons are continuous-interval tests using integers.
    def envelopes(ids):
        out = [set() for _ in range(NB)]
        if not ids:
            return out
        def visit(ids, l, r, i, j, depth):
            if len(ids) > 1:
                m = (l+r)//2
                w = max(ids, key=lambda t: (A[t]*m + 2*B[t]*K)*m + E[t]*K*K)
                keep = [w]
                for t in ids:
                    if t == w:
                        continue
                    a = A[w]-A[t]
                    b = (B[w]-B[t])*K
                    e = (E[w]-E[t])*K*K
                    if ((a*l+2*b)*l+e < 0 or (a*r+2*b)*r+e < 0 or
                        (a > 0 and a*l+b < 0 < a*r+b and a*e < b*b)):
                        keep.append(t)
                ids = keep
            if len(ids) == 1 or (j-i == 1 and (len(ids) <= 3 or depth == 12)):
                for h in range(i, j):
                    out[h].update(ids)
                return
            m = (l+r)//2
            if j-i == 1:
                visit(ids, l, m, i, j, depth+1)
                visit(ids, m, r, i, j, depth+1)
            else:
                h = (i+j)//2
                visit(ids, l, m, i, h, depth+1)
                visit(ids, m, r, h, j, depth+1)
        visit(ids, 0, U*K, 0, NB, 0)
        return out

    def combinations(sizes):
        if not sizes:
            return {()}
        return {tuple(sorted(kids)) for h in range(NB)
                for kids in product(*(bins[z][h] for z in sizes))}

    for z in range(1, n//2+1):
        parts = [()] if z == 1 else [(z-1,)]
        parts += [(i, z-1-i) for i in range(1, (z-1)//2+1)]
        groups = [{}, {}]
        for sizes in parts:
            for kids in combinations(sizes):
                h = S+s-sum(A[t] for t in kids)
                b = (1-len(kids))*S+sum(B[t] for t in kids)
                assert h > 0
                # M(a) <= (a2*a^2 + 2*b1*a + e0)/S on a >= 0.
                # Round every coefficient upward after eliminating x.
                coeff = (-S+ceildiv(S*S, h), ceildiv(S*b, h),
                         sum(E[t] for t in kids)+ceildiv(b*b, h))
                can = sizes == spec.get(z) and all(canonical[t] for t in kids)
                if coeff not in groups[can]:
                    groups[can][coeff] = store(*coeff, kids, can)
        other = envelopes(list(groups[0].values()))
        cq = list(groups[1].values())
        assert len(cq) == int(z in spec)
        bins[z] = [tuple(sorted(ids.union(cq))) for ids in other]
        if z % 10 == 0 or z == n//2:
            print("size", z, "generated", sum(map(len, groups)), "retained",
                  len(set().union(*bins[z])), "max/bin", max(map(len, bins[z])), flush=True)

    # Odd-order trees have a unique centroid. Its degree may be TWO
    # even when the tree's actual maximum degree is three.
    half = n//2
    parts = [(half, half)]
    parts += [(i, j, n-1-i-j) for i in range(1, half+1)
              for j in range(i, half+1) if j <= n-1-i-j <= half]
    best = [None, None]
    counts = [0, 0]
    for sizes in parts:
        for kids in combinations(sizes):
            h = s-sum(A[t] for t in kids)
            b = (2-len(kids))*S+sum(B[t] for t in kids)
            assert h > 0
            value = sum(E[t] for t in kids)+ceildiv(b*b, h)
            can = sizes == spec[n] and all(canonical[t] for t in kids)
            counts[can] += 1
            if best[can] is None or value > best[can][0]:
                best[can] = value, kids
    print("root candidates [non-C,C]", counts, "root upper numerators /", S,
          [x[0] for x in best], "threshold numerator", (n-1)*S, flush=True)
    assert counts[1] == 1 and best[1][0] >= (n-1)*S

    # Rebuild the representative achieving the largest rounded rival bound.
    G = nx.Graph()
    G.add_node(0)
    def attach(p, t):
        v = len(G)
        G.add_edge(p, v)
        for u in children[t]:
            attach(v, u)
    for t in best[0][1]:
        attach(0, t)
    assert len(G) == n and not nx.is_isomorphic(G, C)
    tl, th = radius_bounds(G)
    print("largest-bound rival: degree", max(dict(G.degree()).values()),
          "rho bounds /", Q, (tl, th), "parents in vertex order 1..n-1:",
          [min(G[v]) for v in range(1, n)], flush=True)
    if best[0][0] < (n-1)*S:
        # For a hypothetical rival of radius r <= qbar/Q, normalize its
        # Perron vector x to sum r. Then x_i=(Dx)_i/r is in [0,diam],
        # (L+2I/r)x=tau and tau^T x=n-1 by the inverse identity.
        # Its objective at s/S is therefore >= n-1, contradicting the
        # certified upper bound for the non-C class.
        print("CERTIFIED: every non-C rival has rho >", Fraction(qbar, Q), flush=True)
    elif th < lo:
        print("COUNTEREXAMPLE CERTIFIED by disjoint distance bounds", flush=True)
    else:
        print("INCONCLUSIVE upper bound; not a certified counterexample", flush=True)

for n in (47, 91):
    experiment(n)
```
