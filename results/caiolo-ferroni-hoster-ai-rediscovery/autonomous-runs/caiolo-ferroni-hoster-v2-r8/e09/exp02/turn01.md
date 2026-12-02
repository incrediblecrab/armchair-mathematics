```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb
import numpy as np
import sympy as sp

N = 1 << 16
z = sp.Symbol("z")

def grid_ranks(a, b):
    def slopes(t):
        return ((0, 1), (1, 0), (1, 1), (1, t))

    cols = [tuple(i*j % 7 for i in u for j in v)
            for u in slopes(a) for v in slopes(b)]
    rank = bytearray(N)
    bases = [None] * N
    bases[0] = (None,) * 4
    for t in range(1, N):
        bit = t & -t
        parent = t ^ bit
        r = rank[parent]
        if r < 4:
            basis = bases[parent]
            v = cols[bit.bit_length()-1]
            for j in range(4):
                c = v[j]
                if not c:
                    continue
                if basis[j] is None:
                    inv = pow(c, -1, 7)
                    row = tuple(inv*x % 7 for x in v)
                    basis = basis[:j] + (row,) + basis[j+1:]
                    r += 1
                    break
                v = tuple((x-c*y) % 7 for x, y in zip(v, basis[j]))
            if r < 4:
                bases[t] = basis
        rank[t] = r
    return rank

def cyclic_layers(rank):
    layers = [[] for _ in range(13)]
    for t in range(N):
        s = t
        while s:
            bit = s & -s
            if rank[t ^ bit] != rank[t]:
                break
            s ^= bit
        else:
            layers[t.bit_count()-rank[t]].append(t)
    return [np.array(layer, dtype=np.intp) for layer in layers]

def chow(layers):
    # Object arrays keep all coefficient and submask sums in Python integers.
    H = np.zeros((N, 13), dtype=object)
    for k, ids in enumerate(layers):
        H[ids, k] = (-1)**k
    for k, ids in enumerate(layers):
        w = max(1, k)
        if k:
            p = H[ids]
            assert (p[:, k:] == 0).all()
            assert (p[:, :k] == p[:, :k][:, ::-1]).all()
        if k == 12 or not len(ids):
            continue
        sums = np.zeros((N, w), dtype=object)
        sums[ids] = H[ids, :w]
        for j in range(16):
            chunks = sums.reshape(-1, 2, 1 << j, w)
            chunks[:, 1] += chunks[:, 0]
        for r in range(k+1, 13):
            targets = layers[r]
            d = r-k
            delta = sums[targets]
            if d % 2 == 0:
                delta = -delta
            dest = H[targets]
            for j in range(d+1):
                dest[:, j:j+w] += delta
            H[targets] = dest
    return H

@lru_cache(None)
def gamma(h):
    D = len(h)-1
    g = []
    for k in range(D//2+1):
        g.append(h[k]-sum(c*comb(D-2*j, k-j) for j, c in enumerate(g)))
    assert g[0] > 0 and min(g) >= 0
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def variations(signs):
    s = [i for i in signs if i]
    return sum(a != b for a, b in zip(s, s[1:]))

@lru_cache(None)
def certificate(g):
    p = sp.Poly.from_list(g[::-1], z, domain=sp.QQ)
    s = p.sqf_part()
    chain = s.sturm()
    plus = [int(sp.sign(f.LC())) for f in chain]
    minus = [v*(-1)**f.degree() for v, f in zip(plus, chain)]
    zero = [int(sp.sign(f.TC())) for f in chain]
    return (p.degree(), s.degree(), variations(minus),
            variations(zero), variations(plus))

all_polys = set()
all_profiles = Counter()
for a, b, expected in [(2, 2, 8), (2, 3, 0), (3, 3, 12)]:
    rank = grid_ranks(a, b)
    trans = sum(rank[sum(1 << (4*i+j) for i, j in enumerate(p))] == 3
                for p in permutations(range(4)))
    assert trans == expected
    layers = cyclic_layers(rank)
    H = chow(layers)
    targets = {t for t in range(N) if rank[t] == 4 and t.bit_count()-4 >= 5
               and any(((t >> j) & 15).bit_count() >= 3 for j in (0, 4, 8, 12))}
    seen = set()
    print("grid", (a, b), "coplanar transversals", trans,
          "cyclic masks by nullity", list(map(len, layers)), flush=True)
    for r in range(5, 13):
        distinct = {}
        profiles = Counter()
        for idx in layers[r]:
            t = int(idx)
            if t not in targets:
                continue
            seen.add(t)
            g = gamma(tuple(H[t, :r]))
            distinct.setdefault(g, t)
            c = certificate(g)
            profiles[c] += 1
        for g, t in distinct.items():
            deg, sfdeg, vm, v0, vp = certificate(g)
            if vm-v0 != sfdeg:
                print("CANDIDATE", (a, b), f"0x{t:04x}", g,
                      "(deg,sfdeg,V-,V0,V+)", certificate(g), flush=True)
        all_profiles.update(profiles)
        all_polys.update(distinct)
        print("dual rank", r, "distinct Gamma", len(distinct),
              "(deg,sfdeg,V-,V0,V+) -> mask count", dict(profiles))
    assert seen == targets
    g = gamma(tuple(H[0xffff, :12]))
    print("full mask 0xffff", (a, b), "Gamma ascending", g,
          "Sturm", certificate(g), "tested masks", len(seen), flush=True)
print("all grids:", sum(all_profiles.values()), "labeled cases;",
      len(all_polys), "distinct Gamma;", dict(all_profiles))
```
