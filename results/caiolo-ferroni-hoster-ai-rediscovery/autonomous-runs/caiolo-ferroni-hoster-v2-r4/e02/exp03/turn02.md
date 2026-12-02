```python
from itertools import permutations
from math import comb
import networkx as nx

def reps(m):
    seen = set()
    for tail in permutations(range(1, m)):
        p = (0,) + tail
        if p in seen:
            continue
        for q in (p, tuple(p.index(i) for i in range(m))):
            for a in range(m):
                for s in (-1, 1):
                    for t in (-1, 1):
                        seen.add(tuple(t*(q[(a+s*i) % m] - q[a]) % m
                                       for i in range(m)))
        yield p

def exact_chow(p, edges):
    m = len(p)
    r, n = m + 1, 3*m
    mask = (1 << m) - 1

    # For even spoke set s, rim edge i has parity equal to the prefix
    # parity of s through vertex i, up to complementing the whole rim.
    def rim(s):
        a = 0
        for i in range(m):
            if (s & ((2 << i)-1)).bit_count() & 1:
                a |= 1 << i
        return a

    even = set()
    for s in range(mask+1):
        if s.bit_count() & 1:
            continue
        t = sum(1 << p[i] for i in range(m) if s >> i & 1)
        u, v = rim(s), rim(t)
        for a in (u, u ^ mask):
            for b in (v, v ^ mask):
                even.add(a | (b << m) | (s << (2*m)))
    assert len(even) == 1 << r

    # A bridgeless edge set is exactly a union of even subgraphs.
    cyclic = {0}
    for C in even:
        cyclic.update([D | C for D in cyclic])

    def corank(D):
        par = list(range(2*m))
        components = 2*m
        bits = D
        while bits:
            b = bits & -bits
            bits ^= b
            u, v = edges[b.bit_length()-1]
            while u != par[u]:
                u = par[u]
            while v != par[v]:
                v = par[v]
            if u != v:
                par[u] = v
                components -= 1
        flat_rank = n - D.bit_count() + 1 - components
        return r - flat_rank

    order = sorted((corank(D), D) for D in cyclic)
    assert order[0] == (0, 0) and order[-1] == (r, (1 << n)-1)
    # Index the D' contained in D using three subset-zeta transforms.
    tables = []
    for shift in (0, m, 2*m):
        tab = [0]*(mask+1)
        for i, (_, D) in enumerate(order):
            tab[(D >> shift) & mask] |= 1 << i
        for j in range(m):
            b = 1 << j
            for z in range(mask+1):
                if z & b:
                    tab[z] |= tab[z ^ b]
        tables.append(tab)

    # Evaluate the flat recurrence at B. By Thm 4.9 every coefficient
    # is <= n^r 2^(r-1): at most n choices per cover, weight <= 2^(r-1).
    B = 1 << ((n**r).bit_length() + r)
    weight = [(-1)**j * sum(B**k for k in range(j+1)) for j in range(r+1)]
    term = [[0]*len(order) for _ in range(r+1)]
    for i, (d, D) in enumerate(order):
        if d == 0:
            h = 1
        else:
            sub = (tables[0][D & mask] & tables[1][(D >> m) & mask]
                   & tables[2][D >> (2*m)]) ^ (1 << i)
            assert sub >> i == 0
            h = (-B)**d
            while sub:
                b = sub & -sub
                sub ^= b
                h -= term[d][b.bit_length()-1]
            assert 0 < h < B**d
        for upper_d in range(d+1, r+1):
            term[upper_d][i] = weight[upper_d-d]*h

    H = tuple(h // B**k % B for k in range(m+1))
    rem, g = list(H), []
    for j in range(m//2+1):
        a = rem[j]
        g.append(a)
        for k in range(m-2*j+1):
            rem[j+k] -= a*comb(m-2*j, k)
    assert not any(rem)
    return H, tuple(g), len(order)

def disc(g):
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def scaled(g, q):
    return sum(a*(-1)**j*q**(len(g)-1-j) for j, a in enumerate(g))

previous = {
    5: [(222,4527,6642), (228,4642,6785), (240,4864,7052)],
    6: [(714,29279,101632,24490), (750,30610,105673,25348),
        (736,30078,103995,24987), (756,30941,106871,25644),
        (816,33141,113446,27030), (774,31557,108658,26010),
        (784,32037,110212,26369), (756,30882,106623,25582),
        (840,34044,116200,27626)],
    7: [(2238,176773,1220071,998902), (2388,187111,1282922,1044832),
        (2358,184795,1267583,1032854), (2412,189917,1304143,1062914),
        (2442,190706,1304238,1060118), (2652,206503,1404112,1135458)]
}

for m in (5, 6, 7):
    results, matched = [], []
    for p in reps(m):
        edges = ([(i, (i+1) % m) for i in range(m)] +
                 [(m+i, m+(i+1) % m) for i in range(m)] +
                 [(i, m+p[i]) for i in range(m)])
        planar = nx.check_planarity(nx.Graph(edges))[0]
        H, g, nf = exact_chow(p, edges)
        D = disc(g)
        adj = sum((p[(i+1) % m]-p[i]) % m in (1, m-1) for i in range(m))
        name = ''.join(map(str, p))
        if D <= 0 or min(g) <= 0:
            print("RECHECK", m, name, g, D, H, flush=True)
        if planar:
            print("planar control", m, name, nf, g, D, flush=True)
        else:
            if m < 7 or (0 < adj < m and len(matched) < 6):
                matched.append(g)
            results.append((D, name, adj, g, H, nf))
    assert matched == previous[m]
    print("m", m, "nonplanar", len(results), "EL cross-checks", len(matched),
          "distinct gamma", len({z[3] for z in results}), flush=True)
    print("disc min", min(results), "disc max", max(results), flush=True)
    for q in ((16,) if m == 5 else (16, 2)):
        vals = [scaled(z[3], q) for z in results]
        print("q", q, "range q^k Gamma(-1/q)", min(vals), max(vals), flush=True)
    print("disc ranges by preserved adjacencies",
          [(a, min(z[0] for z in results if z[2] == a),
               max(z[0] for z in results if z[2] == a))
           for a in sorted({z[2] for z in results})], flush=True)
```
