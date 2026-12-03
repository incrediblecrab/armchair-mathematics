```python
from collections import Counter
from itertools import combinations
from math import comb
from time import monotonic
import networkx as nx

def katona(m, p):
    r, free = divmod(m - p, 2)
    return (1 << free) * sum(comb(p + 2*r, k) for k in range(r + 1))

def benchmark(t, c):
    n = 3*t + c
    return max(katona(m, t) * katona(n-m, 2*t)
               for m in range(t, n-2*t+1))

def B(t, c):
    return (1 << (c-4)) * (2*t*t + 9*t + 11)

def weight(v, t):
    i, j, _ = v
    return comb(t-1, i) * comb(2*t+1, j)

def margins(v, w, t, c):
    i, j, T = v
    h, k, U = w
    x, y = t-1, 2*t+1
    return (max(0, x-i-h) + max(0, j+k-y) + (T & U).bit_count() - t,
            max(0, i+h-x) + max(0, y-j-k) + c - (T | U).bit_count() - 2*t)

def compatible(v, w, c):
    i, j, T = v
    h, k, U = w
    return ((T & U).bit_count() >= 1+i+h
            and 1+c-(T | U).bit_count() >= j+k)

def run(c, shifted=False, deadline=None):
    V = [(i,j,T) for i in range(3) for j in range(3-i) for T in range(1 << c)
         if compatible((i,j,T), (i,j,T), c)]
    all_at_6 = [(i,j,T) for i in range(6) for j in range(14) for T in range(1 << c)]
    assert set(V) == {v for v in all_at_6 if min(margins(v,v,6,c)) >= 0}
    assert all(compatible(v,w,c) == (min(margins(v,w,6,c)) >= 0)
               for v in V for w in V)
    assert all(benchmark(t,c) == B(t,c) for t in (6,7,8,50))

    # If needed, left-shift only the labeled coordinates. These shifts preserve
    # feasibility and the number of traces at each (i,j). A retained trace
    # then forces every same-size trace componentwise to its left.
    def closure(v):
        if not shifted:
            return [v]
        i,j,T = v
        inds = lambda s: [k for k in range(c) if s >> k & 1]
        a = inds(T)
        return [(i,j,U) for U in range(1 << c) if U.bit_count() == len(a)
                and all(b <= e for b,e in zip(inds(U), a))]
    cl = {v: closure(v) for v in V}
    G = nx.Graph()
    G.add_nodes_from(v for v in V if all(compatible(a,b,c)
                     for a in cl[v] for b in cl[v]))
    G.add_edges_from((v,w) for v,w in combinations(list(G),2)
                     if all(compatible(a,b,c) for a in cl[v] for b in cl[w]))
    print("graph", c, "shifted", shifted, "vertices", len(G),
          "edges", G.number_of_edges(), flush=True)

    # Encode each quadratic D=B-|F| by D(6), delta D(6), delta^2 D(6).
    def diffs(f):
        a,b,d = (f(t) for t in (6,7,8))
        return a, b-a, d-2*b+a
    bd = diffs(lambda t: B(t,c))
    wd = {v: diffs(lambda t: weight(v,t)) for v in G}
    multiplicity, example = Counter(), {}
    start = monotonic()
    for num, Q in enumerate(nx.find_cliques(G), 1):
        if deadline and num % 1024 == 0 and monotonic()-start > deadline:
            print("switching to exact shifted search after", num, "cliques", flush=True)
            return False
        key = tuple(bd[k]-sum(wd[v][k] for v in Q) for k in range(3))
        multiplicity[key] += 1
        if key not in example:
            example[key] = sorted(Q)

    def evaluate(key, k):
        a,b,d = key
        return a + b*k + d*k*(k-1)//2

    def minimizing_offset(key):
        a,b,d = key
        if d < 0 or (d == 0 and b < 0):
            k = 1
            while evaluate(key,k) >= 0:
                k *= 2
            return k  # A strict win suffices in the unbounded case.
        return max(0, (-b+d-1)//d) if d else 0

    rows = []
    for key in multiplicity:
        k = minimizing_offset(key)
        rows.append((evaluate(key,k), 6+k, key, multiplicity[key]))
    rows.sort()
    print("maximal cliques", sum(multiplicity.values()), "distinct quadratics", len(rows))
    print("componentwise minima of deficit coefficients",
          tuple(min(key[h] for key in multiplicity) for h in range(3)))
    print("smallest deficits (min deficit, t, coefficients, multiplicity)", rows[:8])
    print("identical benchmark polynomials", multiplicity[(0,0,0)])
    print("smallest strictly positive minimum", next((r for r in rows if r[0]>0), None))
    val,t,key,_ = rows[0]
    Q = example[key]
    assert all(min(margins(v,w,t,c)) >= 0 for v in Q for w in Q)
    N = sum(weight(v,t) for v in Q)
    assert benchmark(t,c)-N == val
    print("best witness", "t", t, "count", N, "product", benchmark(t,c),
          "min margins", tuple(min(margins(v,w,t,c)[h] for v in Q for w in Q)
                               for h in range(2)))
    if val < 0:
        print("WIN: retained (X omissions, Y inclusions, labeled bitmask)", Q)
    return True

for c in (4,5):
    if not run(c, deadline=55):
        run(c, shifted=True)
```
