```python
from fractions import Fraction
from math import comb, prod
import numpy as np
import sympy as sp

def lattice(n, sites, mult):
    edges = []
    m = dict(zip(sites, mult))
    for i in range(n):
        triple = sum(1 << ((i+j) % n) for j in (0, 1, 3))
        edges.extend([triple] * m.get(i, 1))
    steps = [1 << i for i in range(len(edges))]
    N = 1 << len(edges)
    touched = np.zeros(N, dtype=np.uint16)
    size = np.zeros(N, dtype=np.uint8)
    for q, e in zip(steps, edges):
        touched[q:2*q] = touched[:q] | e
        size[q:2*q] = size[:q] + 1
    pop = np.array([s.bit_count() for s in range(1 << n)], dtype=np.uint8)
    bad = pop[touched] <= size
    bad[0] = False
    for q in steps:
        v = bad.reshape(-1, 2, q)
        v[:, 1] |= v[:, 0]
    rank = np.where(bad, 0, size)
    for q in steps:
        v = rank.reshape(-1, 2, q)
        np.maximum(v[:, 1], v[:, 0], out=v[:, 1])
    r = int(rank[-1])
    assert r == n-1
    flat = np.ones(N, dtype=bool)
    for q in steps:
        v = rank.reshape(-1, 2, q)
        flat.reshape(-1, 2, q)[:, 0] &= v[:, 0] < v[:, 1]
    levels = [np.flatnonzero(flat & (rank == j)) for j in range(r+1)]
    mu = sum((-1)**int(s) for s in size[rank == r])
    return N, steps, levels, (-1)**r * mu

def flag_gamma(N, steps, levels):
    r = len(levels)-1
    d = r-1
    full = (1 << d)-1
    f = [0] * (1 << d)
    f[0] = 1

    def extend(mask, first, below):
        for j in range(first, r):
            s = mask | (1 << (j-1))
            idx = levels[j]
            w = below[idx]
            f[s] = int(w.sum())
            if j < d:
                z = np.zeros(N, dtype=np.int64)
                z[idx] = w
                for q in steps:
                    v = z.reshape(-1, 2, q)
                    v[:, 1] += v[:, 0]
                extend(s, j+1, z)

    extend(0, 1, np.ones(N, dtype=np.int64))
    beta = f[:]
    for i in range(d):
        for s in range(1 << d):
            if s & (1 << i):
                beta[s] -= beta[s ^ (1 << i)]
    assert min(beta) >= 0
    G = [0] * (1 + d//2)
    for s in range(1 << (d-1)):
        if not (s & (s << 1)):
            G[s.bit_count()] += beta[full ^ s]
    return G

def kernel_H(N, steps, levels):
    r = len(levels)-1
    h = np.zeros((N, r+1), dtype=np.int64)
    for k in range(r, -1, -1):
        A = levels[k]
        h[A, r-k] += (-1)**(r-k)
        width = max(1, r-k)
        assert not h[A, width:].any()
        if k == 0:
            return [int(v) for v in h[0, :r]]
        z = np.zeros((N, width), dtype=np.int64)
        z[A] = h[A, :width]
        for q in steps:
            v = z.reshape(-1, 2, q, width)
            v[:, 0] += v[:, 1]
        for j in range(k):
            B = levels[j]
            term = (-1)**(k-j+1) * z[B]
            for shift in range(k-j+1):
                h[B, shift:shift+width] += term

def lift(G, d):
    h = [0] * (d+1)
    for j, g in enumerate(G):
        for i in range(d-2*j+1):
            h[i+j] += g * comb(d-2*j, i)
    return h

t = sp.symbols("t")
def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    if p.is_zero:
        return "zero"
    s = p.sqf_part()
    return (p.degree(), s.degree(), int(s.count_roots(-sp.oo, 0)),
            int(s.count_roots(0, sp.oo)))

def cleared(g, z):
    p, q = z.numerator, z.denominator
    return sum(c * (-p)**j * q**(len(g)-1-j) for j, c in enumerate(g))

def separators(families):
    k = len(families[0][0])-1
    rows = [g for D in families for g in D]
    constants = [D[0] for D in families]
    if not all(g[0] >= 0 and g[-1] >= 0 for g in rows):
        return None
    if not all(g[0] > 0 and g[-1] > 0 for g in constants):
        return None
    for budget in (5, 9, 17, 33, 65, 129, 257):
        probes = sorted({Fraction(p,q) for p in range(1,budget)
                         for q in range(1,budget-p+1)})
        cert = []
        for z in probes:
            sign = (-1)**(len(cert)+1)
            vals = [sign*cleared(g,z) for g in rows]
            if min(vals) >= 0 and all(sign*cleared(g,z)>0 for g in constants):
                cert.append((str(-z), min(vals),
                             min(sign*cleared(g,z) for g in constants)))
                if len(cert) == k-1:
                    return cert
    return None

for n in (8, 10):
    families = []
    for sites in ((0,n-1,n-3), (0,1,2)):
        grid = []
        flat_counts = []
        for s in range(8):
            m = tuple(2 + ((s >> i) & 1) for i in range(3))
            N, steps, levels, abs_mu = lattice(n, sites, m)
            G = flag_gamma(N, steps, levels)
            assert G[0] == abs_mu
            assert kernel_H(N, steps, levels) == lift(G, n-2)
            grid.append(G)
            flat_counts.append(sum(map(len, levels)))
        D = [g[:] for g in grid]
        for i in range(3):
            for s in range(8):
                if s & (1 << i):
                    D[s] = [a-b for a,b in zip(D[s], D[s ^ (1 << i)])]
        families.append(D)
        print("n, sites:", n, sites, "flat counts (mask order):", flat_counts)
        for s,g in enumerate(D):
            print("D", s, g, "degree/squarefree/negative/positive:", sturm(g))
        u = (0, 35, 10**6)
        unequal = [sum(D[s][j]*prod(u[i] for i in range(3) if s & (1<<i))
                       for s in range(8)) for j in range(len(D[0]))]
        print("G(2,37,1000002):", unequal, "Sturm:", sturm(unequal))
        print("family probes (t, minimum signed cleared coefficient, signed constant):",
              separators([D]), flush=True)
    print("both templates, n =", n, "endpoint coefficient minima:",
          min(g[0] for D in families for g in D),
          min(g[-1] for D in families for g in D),
          "joint probes:", separators(families), flush=True)
```
