```python
from functools import cache
from itertools import product
from math import comb, prod
from fractions import Fraction

def literal_test(p, ks):
    r, n = len(p), sum(p)
    E = (1 << n) - 1
    offsets = [sum(p[:i]) for i in range(r)]
    bundles = [((1 << h) - 1) << o for h, o in zip(p, offsets)]

    @cache
    def bicircular_rank(occupancy):
        parent = list(range(r))
        def find(i):
            while parent[i] != i:
                i = parent[i]
            return i
        for i, count in enumerate(occupancy):
            if count:
                parent[find(i)] = find((i + 1) % r)
        vertices, edges = [0]*r, [0]*r
        for i, count in enumerate(occupancy):
            c = find(i)
            vertices[c] += 1
            edges[c] += count
        return sum(min(v, e) for v, e in zip(vertices, edges))

    ranks = bytearray(bicircular_rank(tuple(min(2, (m & b).bit_count()) for b in bundles))
                      for m in range(E + 1))
    code = [sum(1 << (o+j) for o, j in zip(offsets, a))
            for a in product(*(range(h) for h in p)) if sum(a) % max(p) == 0]
    assert len(code) == prod(p)//max(p)
    for i, a in enumerate(code):
        assert ranks[a] == r
        for b in code[:i]:
            assert (a & b).bit_count() < r-1

    def gamma(h):
        rem = list(h)
        g = []
        for j in range((r-1)//2+1):
            g.append(rem[j])
            for i in range(r-2*j):
                rem[j+i] -= g[-1]*comb(r-1-2*j, i)
        assert not any(rem)
        return tuple(g)

    def calc(k):
        rank = ranks.copy()
        for a in code[:k]:
            rank[a] -= 1
        flats = []
        for m, j in enumerate(rank):
            left = E ^ m
            while left:
                bit = left & -left
                if rank[m | bit] == j:
                    break
                left ^= bit
            else:
                flats.append(m)
        flats.sort(key=lambda m: (rank[m], m))
        idx = {m: i for i, m in enumerate(flats)}
        rho = [rank[m] for m in flats]
        up = [[] for _ in flats]
        for t, m in enumerate(flats):
            s = m
            while True:
                i = idx.get(s)
                if i is not None:
                    up[i].append(t)
                if not s:
                    break
                s = (s-1) & m

        # Directly form chi^rev_{s,t} = sum_{s<=w<=t} mu(s,w)x^rk(s,w).
        # Divide its sign twist by x-1, then invert the reduced kernel.
        H = [None]*len(flats)
        H[-1] = (1,)
        for s in range(len(flats)-2, -1, -1):
            chi = {t: [0]*(rho[t]-rho[s]+1) for t in up[s]}
            h = [0]*(r-rho[s])
            for w in up[s]:
                j = rho[w]-rho[s]
                mu = 1 if w == s else -sum(chi[w])
                for t in up[w]:
                    chi[t][j] += mu
                if w == s:
                    continue
                a = chi[w]
                assert sum(a) == 0
                sign = (-1)**j
                q = 0
                for i in range(j):
                    q -= sign*a[i]
                    if q:
                        for b, c in enumerate(H[w]):
                            h[i+b] += q*c
            H[s] = tuple(h)
        return len(flats), H[0], gamma(H[0])

    out = {}
    for k in ks:
        f, h, g = calc(k)
        out[k] = (f, h, g)
        signs = tuple(sum(c*t**i for i, c in enumerate(g)) for t in
                      (Fraction(-7, 4), Fraction(-1, 8), Fraction(0)))
        print("p", p, "k", k, "flats", f, "H", h, "G", g,
              "G(-7/4), G(-1/8), G(0)", tuple(map(str, signs)), flush=True)
        assert signs[0] > 0 > signs[1] and signs[2] > 0
    f0, _, g0 = out[0]
    for k, (f, _, g) in out.items():
        assert f == f0 - k*(r-1)
        assert g == tuple(a+k*b for a, b in zip(g0, (-1, -114, -720, -272)))
    return out

a = literal_test((2,)*7, (0, 1, 32, 64))
assert a[0][2] == (715, 44452, 190791, 53276)
assert a[64][2] == (651, 37156, 144711, 35868)
b = literal_test((4, 2, 3, 2, 2, 2, 2), (0, 47, 96))
```
