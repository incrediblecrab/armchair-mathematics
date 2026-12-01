```python
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb, factorial
import networkx as nx
import sympy as sp

x = sp.Symbol("x")

@cache
def splits(n):
    # Allocate n labeled empty neighborhoods to empty, AB, AC, BC, ABC.
    return [(z, a, b, c, comb(n, z)*comb(n-z, a)*comb(n-z-a, b)*comb(n-z-a-b, c))
            for z in range(n+1) for a in range(n-z+1)
            for b in range(n-z-a+1) for c in range(n-z-a-b+1)]

@cache
def keep(n):
    return [(i, comb(n, i)) for i in range(n+1)]

@cache
def graph_data(m, e, z, a, b, c):
    t = m-z-a-b-c
    graph = nx.Graph()
    graph.add_nodes_from(range(3+m))
    if e:
        graph.add_edge(0, 1)
    v = 3+z
    for count, hubs in ((a,(0,1)), (b,(0,2)), (c,(1,2)), (t,(0,1,2))):
        for _ in range(count):
            graph.add_edges_from((v,h) for h in hubs)
            v += 1
    assert v == 3+m
    good = not nx.has_bridges(graph)
    assert good == all(graph.degree(h) != 1 for h in range(3))
    return good, graph.number_of_edges(), nx.number_connected_components(graph)

def compute(m, eps):
    ranks, orbit = {}, {}
    for e in range(eps+1):
        for z, a, b, c, mult in splits(m):
            good, size, components = graph_data(m,e,z,a,b,c)
            if good:
                key = (e,z,a,b,c)
                ranks[key] = 3*m+eps-size+1-components
                orbit[key] = mult
    top = (0,m,0,0,0)
    R = ranks[top]
    assert R == 2*m-2+eps
    assert sum(orbit[k] for k in ranks if ranks[k] == 1) == 3*m+eps
    aug = {}
    for key in sorted(ranks, key=ranks.get):
        e,z,a,b,c = key
        r = ranks[key]
        if r == 0:
            assert key == (eps,0,0,0,0)
            aug[key] = [1]
            continue
        row = defaultdict(int)
        for ia, wa in keep(a):
            for ib, wb in keep(b):
                for ic, wc in keep(c):
                    w = wa*wb*wc
                    for iz, ja, jb, jc, u in splits(z):
                        for ee in range(e,eps+1):
                            row[ee,iz,ia+ja,ib+jb,ic+jc] += w*u
        if key == top:
            assert all(row[k] == v for k,v in orbit.items())
        assert row.pop(key) == 1
        sums = [[0]*(q+1) for q in range(r)]
        for sub, mult in row.items():
            if sub not in ranks:
                continue
            q = ranks[sub]
            assert q < r
            dest = sums[q]
            for j, v in enumerate(aug[sub]):
                dest[j] += mult*v
        # Proposition 4.6: multiply each rank-group by its signed geometric sum.
        diff = [0]*(r+2)
        for q, src in enumerate(sums):
            d = r-q
            sign = 1 if d%2 else -1
            for j, v in enumerate(src):
                diff[j] += sign*v
                diff[j+d+1] -= sign*v
        f, acc = [], 0
        for v in diff[:-1]:
            acc += v
            f.append(acc)
        assert f == f[::-1]
        aug[key] = f
        if key == top:
            # Check both forms of Proposition 4.7 independently.
            h, xh = f.copy(), f.copy()
            for q, src in enumerate(sums):
                d = r-q
                sign = (-1)**d
                for j,v in enumerate(src):
                    h[j+d] += sign*v
                    xh[j] += sign*v
            assert h[-1] == 0 and xh == [0]+h[:-1]
            H = h[:-1]
    assert H == H[::-1] and H[0] > 0
    rem, gamma = H.copy(), []
    for i in range((R-1)//2+1):
        g = rem[i]
        gamma.append(g)
        for j in range(R-2*i):
            rem[i+j] -= g*comb(R-1-2*i,j)
    assert not any(rem) and min(gamma) >= 0
    return R, sum(orbit.values()), H, gamma

def certificate(gamma):
    G = sp.Poly.from_list(gamma[::-1], x, domain=sp.ZZ)
    W = G.sqf_part()
    n = W.degree()
    a, *tail = map(int,W.all_coeffs())
    # Integer Newton sums for roots of W scaled by a. The Hermite
    # matrix is diagonally congruent to the unscaled one.
    coeff = [1]+[v*a**i for i,v in enumerate(tail)]
    s = [n]
    for k in range(1,2*n-1):
        v = sum(coeff[j]*s[k-j] for j in range(1,min(n,k-1)+1))
        s.append(-v-(k*coeff[k] if k <= n else 0))
    M = sp.Matrix(n,n,lambda i,j: s[i+j])
    def minor(I):
        return M.extract(I,I).det(method="domain-ge")
    leading = [minor(list(range(k))) for k in range(1,n+1)]
    if not all(d > 0 for d in leading):
        for k in range(1,n+1):
            for I in combinations(range(n),k):
                d = minor(I)
                if d < 0:
                    return n, leading, (I,sp.Rational(d,a**(2*sum(I)))), []
        raise AssertionError("square-free Hermite matrix neither PD nor indefinite")
    # Compact independent certificates: starting at zero, record the
    # exponents k for which the sign at -2^k changes.
    exponents, last = [], sp.sign(W.eval(0))
    for k in range(-60,61):
        sign = sp.sign(W.eval(-sp.Integer(2)**k))
        if sign and sign != last:
            exponents.append(k)
            last = sign
    return n, leading, None, exponents

for m in range(4,11):
    for eps in (0,1):
        R, flats, H, gamma = compute(m,eps)
        n, leading, bad, exps = certificate(gamma)
        print(f"m={m} eps={eps} rank={R} flats={flats} G(ascending)={gamma}", flush=True)
        if bad:
            print("NEGATIVE HERMITE MINOR",bad,
                  "expanded H* =",sp.Poly.from_list(H[::-1],x).as_expr(), flush=True)
        else:
            print("square-free degree",n,"leading Hermite signs",
                  "".join("+" if d>0 else "-" if d<0 else "0" for d in leading),
                  "sign-change exponents",exps, flush=True)
```
