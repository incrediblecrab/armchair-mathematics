```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from collections import Counter, defaultdict
import numpy as np
import sympy as sp

x = sp.Symbol("x")
edges = [(i, 3+j) for i in range(3) for j in range(3)]
triples = list(combinations_with_replacement(range(1, 6), 3))

def components(mask):
    parent = list(range(6))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for e, (i, j) in enumerate(edges):
        if mask >> e & 1:
            parent[root(i)] = root(j)
    return len({root(i) for i in range(6)})

cc = [components(s) for s in range(512)]
bridges = [sum(1 << e for e in range(9)
               if s >> e & 1 and cc[s ^ (1 << e)] > cc[s])
           for s in range(512)]
forests = [s for s in range(512) if s.bit_count() == 6-cc[s]]

def sweep(marked):
    dims = tuple(6 if e in marked else 2 for e in range(9))
    n = prod(dims)
    rmax = sum(m-1 for m in dims)-5
    layers = [[] for _ in range(rmax+1)]
    for i, u in enumerate(product(*(range(m) for m in dims))):
        support = sum(1 << e for e, z in enumerate(u) if z)
        single = sum(1 << e for e, z in enumerate(u) if z == 1)
        if not (single & bridges[support]):
            layers[sum(u)-6+cc[support]].append(i)
    assert layers[0] == [0]
    layers = [np.array(ids, dtype=np.intp) for ids in layers]
    H = np.zeros((n, rmax), dtype=object)
    H[0, 0] = 1
    for r in range(1, rmax+1):
        H[layers[r], :r] = (-1)**(r+1)

    for k in range(1, rmax):
        A = np.zeros((n, k), dtype=object)
        A[layers[k]] = H[layers[k], :k]
        tensor = A.reshape(dims+(k,))
        # Binomial zeta transform: sum rank-k polynomials over labeled subcomplements.
        for axis, m in enumerate(dims):
            rows = np.moveaxis(tensor, axis, 0)
            for s in range(m-1, 0, -1):
                for t in range(s):
                    rows[s] += comb(s, t)*rows[t]
        for r in range(k+1, rmax+1):
            ids = layers[r]
            vals = A[ids] if (r-k) % 2 else -A[ids]
            block = H[ids, :r]
            for shift in range(r-k+1):
                block[:, shift:shift+k] += vals
            H[ids, :r] = block

    answers = {}
    for abc in triples:
        u = [1]*9
        for e, z in zip(marked, abc):
            u[e] = z
        r = sum(abc)+1
        i = np.ravel_multi_index(tuple(u), dims)
        h = tuple(map(int, H[i, :r]))
        assert h == h[::-1] and min(h) > 0
        # Independently H(0)=T_graph(0,1), a signed count of labeled forests.
        h0 = sum((-1)**(5-s.bit_count()) *
                 prod(u[e] for e in range(9) if s >> e & 1) for s in forests)
        assert h[0] == h0
        answers[abc] = h
    print("admissible states", marked, sum(map(len, layers)), flush=True)
    return answers

def variations(values):
    signs = [1 if z > 0 else -1 for z in values if z != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_certificate(h):
    p = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
    q = p.sqf_part()
    seq = [q, q.diff().primitive()[1]]
    while seq[-1].degree() > 0:
        a, b = seq[-2:]
        # Use a positive leading coefficient for pseudo-division so its
        # multiplier is positive; division by -b has the same remainder.
        rem = -a.prem(b if b.LC() > 0 else -b)
        assert not rem.is_zero
        seq.append(rem.primitive()[1])
    return (q.degree(),
            variations([(-1)**f.degree()*f.LC() for f in seq]),
            variations([f.eval(0) for f in seq]),
            variations([f.LC() for f in seq]))

def gamma(h):
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j, i-j) for j, v in enumerate(g)))
    return sp.Poly.from_list(g[::-1], x, domain=sp.ZZ)

tables = {name: sweep(marked) for name, marked in
          [("star", (0, 1, 2)), ("matching", (0, 4, 8))]}
summary = Counter()
by_degree = defaultdict(list)
for name, table in tables.items():
    for abc, h in table.items():
        d = len(h)-1
        sf, vm, vz, vp = sturm_certificate(h)
        summary[d, sf, vm, vz, vp] += 1
        if sf != vm-vz or vz != vp or sf != d:
            print("exception: placement, sizes, H ascending, (sqf degree,V-,V0,V+)",
                  name, abc, h, (sf, vm, vz, vp), flush=True)
        if sf == d == vm-vz:
            by_degree[d].append(gamma(h))
    for abc in [(1,1,1), (1,2,2), (2,2,2), (5,5,5)]:
        h = table[abc]
        print(name, abc, "H ascending through middle", h[:(len(h)+1)//2])
print("counts (degree, sqf degree, V(-inf), V(0), V(+inf))", sorted(summary.items()))

def compare(a, b):
    signs = {(v > w)-(v < w) for v, w in zip(a, b)}
    return tuple(sorted(signs))
cmp = defaultdict(list)
for abc in triples:
    a, b = (tables[name][abc] for name in ("star", "matching"))
    cmp[compare(a, b)].append(abc)
    if abc[:2] == (1,1):
        assert a == b
print("sign sets of coefficients of H_star-H_matching:", dict(cmp))

# Seek short exact sign certificates shared by all cases of a given degree.
for d, gs in sorted(by_degree.items()):
    m = d//2
    if not all(g.degree() == m for g in gs):
        continue
    intervals = [[ab for ab, mult in g.intervals(eps=sp.Rational(1, 10**10))]
                 for g in gs]
    if not all(len(I) == m for I in intervals):
        continue
    points = []
    for j in range(m-1):
        lo = max(I[j][1] for I in intervals)
        hi = min(I[j+1][0] for I in intervals)
        if lo >= hi:
            break
        for den in range(1, 10001):
            t = sp.Rational(sp.floor(lo*den)+1, den)
            if t < hi:
                points.append(t)
                break
    if len(points) == m-1:
        assert all(g.LC() > 0 and g.eval(0) > 0 and
                   all((-1)**(m-j-1)*g.eval(t) > 0 for j,t in enumerate(points))
                   for g in gs)
        print("degree", d, "shared interior gamma separators", points)
```

