```python
from itertools import combinations, permutations, product
from math import comb
import numpy as np
import sympy as sp

t = sp.Symbol("t")
left, right = (1, 2, 3), (4, 5, 6, 7)
cross = list(product(left, right))

def brace_orbits(vertices):
    edges = list(combinations(vertices, 2))
    maps = [dict(zip(vertices, p)) for p in permutations(vertices)]
    for k in range(1, 4):
        remaining = set(combinations(edges, k))
        while remaining:
            rep = min(remaining)
            orbit = {
                tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in rep))
                for p in maps
            }
            assert orbit <= remaining
            remaining -= orbit
            yield rep, len(orbit)

def lattice(edges):
    n = len(edges)
    masks = np.arange(1 << n, dtype=np.int32)
    pc = np.fromiter((i.bit_count() for i in range(1 << n)), dtype=np.int16)
    independent = np.ones(1 << n, dtype=bool)
    for u in range(1 << 7):
        size = u.bit_count()
        if size < 2:
            continue
        induced = sum(1 << i for i, (a, b) in enumerate(edges)
                      if u & (1 << (a-1)) and u & (1 << (b-1)))
        bound = 2*size - 3
        if induced.bit_count() > bound:
            independent &= pc[masks & induced] <= bound
    rank = np.where(independent, pc, 0)
    for e in range(n):
        v = rank.reshape(-1, 2, 1 << e)
        np.maximum(v[:, 0], v[:, 1], out=v[:, 1])
    r = int(rank[-1])
    assert r == 11
    closure = masks.copy()
    for e in range(n):
        bit = 1 << e
        closure[rank[masks | bit] == rank] |= bit
    assert np.array_equal(rank[closure], rank)
    flat = closure == masks
    layers = [np.flatnonzero(flat & (rank == j)) for j in range(r+1)]
    assert layers[0].tolist() == [0] and layers[-1].tolist() == [len(masks)-1]
    # Grouping the Boolean-lattice Mobius function by closure gives mu(0,1).
    signed_mu = (-1)**r * int(np.sum(np.where(pc[rank == r] % 2, -1, 1)))
    return closure, layers, signed_mu

def ascent_gamma(n, closure, layers):
    r = len(layers)-1
    width = (r-1)//2 + 1
    local = np.full(len(closure), -1, dtype=np.int32)
    for layer in layers:
        local[layer] = np.arange(len(layer))
    # A chain's distinct labels determine its successive flats, so even the
    # unrestricted partial-chain counts are bounded by 16!/5! and fit int64.
    D = np.zeros((n+1, 1, width), dtype=np.int64)
    A = np.zeros_like(D)
    D[n, 0, 0] = 1  # sentinel greater than all labels: no artificial first ascent
    for j in range(r):
        F = layers[j]
        nextD = np.zeros((n+1, len(layers[j+1]), width), dtype=np.int64)
        nextA = np.zeros_like(nextD)
        greater = D.sum(axis=0) + A.sum(axis=0)
        lowerD = np.zeros_like(greater)
        for e in range(n):
            bit = 1 << e
            T = closure[F | bit]
            use = ((T ^ F) & (2*bit-1)) == bit  # e is min(T-F)
            dest = local[T[use]]
            greater -= D[e] + A[e]
            np.add.at(nextD[e], dest, greater[use])
            if j < r-1:
                np.add.at(nextA[e, :, 1:], dest, lowerD[use, :-1])
            lowerD += D[e]
        D, A = nextD, nextA
    return tuple(map(int, D[:, 0, :].sum(axis=0)))

def incidence_H(n, layers):
    # Independently solve AH*=B: A_d=(-1)^d(1+...+x^d), B_d=(-x)^d.
    # Superset zeta transforms sum over flats of one upper rank at a time.
    r = len(layers)-1
    h = np.zeros((1 << n, r+1), dtype=np.int64)
    for k, F in enumerate(layers):
        h[F, r-k] = (-1)**(r-k)
    for j in range(r, 0, -1):
        length = r-j+1
        z = np.zeros((1 << n, length), dtype=np.int64)
        z[layers[j]] = h[layers[j], :length]
        for e in range(n):
            v = z.reshape(-1, 2, 1 << e, length)
            v[:, 0] += v[:, 1]
        for k, F in enumerate(layers[:j]):
            d = j-k
            sums = z[F]
            correction = np.zeros((len(F), length+d), dtype=np.int64)
            for s in range(d+1):
                correction[:, s:s+length] += sums
            h[F, :length+d] -= (-1)**d * correction
    assert h[0, r] == 0
    return tuple(map(int, h[0, :r]))

def changes(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

L, R = list(brace_orbits(left)), list(brace_orbits(right))
cases = sorted((len(a)+len(b), a, b, na*nb)
               for a, na in L for b, nb in R if len(a)+len(b) <= 4)
assert len(cases) == 10 and sum(c[3] for c in cases) == 192
scale = 10**6
all_boxes = []
for _, a, b, orbit_size in cases:
    edges = cross + list(a+b)
    n = len(edges)
    closure, layers, signed_mu = lattice(edges)
    gamma = ascent_gamma(n, closure, layers)
    h = incidence_H(n, layers)
    expanded = tuple(sum(g*comb(10-2*i, k-i) for i, g in enumerate(gamma)
                         if 0 <= k-i <= 10-2*i) for k in range(11))
    assert h == expanded and gamma[0] == signed_mu > 0
    P = sp.Poly.from_list(list(reversed(gamma)), t, domain=sp.ZZ)
    Q = P.sqf_part()
    sturm = Q.sturm()
    vm = changes([(-1)**p.degree()*sp.sign(p.LC()) for p in sturm])
    vz = changes([sp.sign(p.eval(0)) for p in sturm])
    intervals = P.intervals(eps=sp.Rational(1, scale**2))
    boxes = [(int(sp.floor(lo*scale)), int(sp.ceiling(hi*scale)))
             for (lo, hi), mult in intervals]
    print("braces", a, b, "orbit", orbit_size, "flats", sum(map(len, layers)),
          "gamma", gamma, "sqf_degree", Q.degree(), "Sturm(-inf,0)", (vm, vz),
          "isolators / 10^6", boxes, flush=True)
    if vm-vz != Q.degree():
        print("DEFICIT: H ascending =", h, "square-free G =", Q.as_expr(), flush=True)
    if len(boxes) == 5:
        gaps = [(boxes[i+1][0]-boxes[i][1], boxes[i+1][1]-boxes[i][0])
                for i in range(4)]
        print("smallest adjacent gap / 10^6:", tuple(map(min, zip(*gaps))), flush=True)
        all_boxes.append(boxes)

if len(all_boxes) == len(cases):
    separators = []
    for i in range(4):
        lo = sp.Rational(max(row[i][1] for row in all_boxes), scale)
        hi = sp.Rational(min(row[i+1][0] for row in all_boxes), scale)
        if lo >= hi:
            break
        for den in range(1, scale+1):
            q = sp.Rational(sp.floor(lo*den)+1, den)
            if q < hi:
                separators.append(q)
                break
    print("Common interior separators, in root order:", separators)
```
