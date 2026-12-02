```python
from functools import cache
from math import comb
import sympy as sp

z = sp.symbols("z")

def endpoint(r, full):
    # P_i: partial transversal on i legs; W_i: union of i whole legs.
    # C: odd transversal before relaxation, (r-1)-partial transversal after.
    @cache
    def H(kind, i):
        if kind == "C":
            return (1,)
        rank = i if kind == "P" else i + 1
        n = r - rank
        # D_{s,top} - B_{s,top} H_{top,top}
        h = [(-1)**(n + 1)] * n

        def add(kind2, j, rank2, count):
            d = rank2 - rank
            assert d > 0
            scale = count * (-1)**(d + 1)
            for a, v in enumerate(H(kind2, j)):
                for b in range(d + 1):
                    h[a + b] += scale * v

        if kind == "P":
            for j in range(i + 1, r - 1):
                add("P", j, j, comb(r-i, j-i) * 2**(j-i))
            for j in range(max(1, i), r - 1):
                add("W", j, j + 1, comb(r-i, j-i))
            add("C", 0, r - 1, 2**(r-i-1) * ((r-i) if full else 1))
        else:
            for j in range(i + 1, r - 1):
                add("W", j, j + 1, comb(r-i, j-i))
        assert h == h[::-1] and h[0] > 0
        return tuple(h)

    h = H("P", 0)
    n = r - 1
    rem = list(h)
    g = []
    for i in range(n//2 + 1):
        a = rem[i]
        g.append(a)
        for j in range(n-2*i + 1):
            rem[i+j] -= a * comb(n-2*i, j)
    assert not any(rem)
    return h, tuple(g)

def audit_rank6(full):
    # Independently enumerate labeled flats from the binary matrix, then
    # compute gamma from flag counts and Theorem 4.9, without using B.
    r = 6
    u = 2**r - 1
    cols = [v for i in range(r) for v in (1 << i, (1 << i) ^ u)]
    N = 1 << (2*r)
    ranks = []
    for A in range(N):
        piv = [0]*r
        for j, v in enumerate(cols):
            if (A >> j) & 1:
                while v:
                    b = v.bit_length()-1
                    if not piv[b]:
                        piv[b] = v
                        break
                    v ^= piv[b]
        rank = sum(bool(v) for v in piv)
        if full and rank == r-1 and all(((A >> (2*i)) & 3) in (1, 2) for i in range(r)):
            rank = r
        ranks.append(rank)
    flats = [[] for _ in range(r+1)]
    for A, rank in enumerate(ranks):
        if all(ranks[A | (1 << j)] > rank for j in range(2*r) if not (A >> j) & 1):
            flats[rank].append(A)
    masks = 1 << (r-1)
    chains = [{0: 1}]
    f = [1]
    for mask in range(1, masks):
        j = mask.bit_length()
        prev = chains[mask ^ (1 << (j-1))]
        row = {B: sum(v for A, v in prev.items() if A & B == A) for B in flats[j]}
        chains.append(row)
        f.append(sum(row.values()))
    beta = f[:]
    for i in range(r-1):
        for mask in range(masks):
            if (mask >> i) & 1:
                beta[mask] -= beta[mask ^ (1 << i)]
    g = [0]*((r-1)//2+1)
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[(masks-1) ^ S]
    return tuple(map(len, flats)), tuple(g)

def separators(g0, g1):
    # Work in s=-z, so the desired gamma roots become positive.
    ps = [sp.Poly.from_list([(-1)**i * g[i] for i in reversed(range(len(g)))], z)
          for g in (g0, g1)]
    roots = []
    for p in ps:
        iv = p.intervals(eps=sp.Rational(1, 2**50))
        if len(iv) != p.degree() or any(m != 1 or a <= 0 for (a, b), m in iv):
            return None, ("endpoint intervals", iv)
        roots.append([ab for ab, m in iv])
    cuts = []
    for i in range(ps[0].degree()-1):
        lo = max(row[i][1] for row in roots)
        hi = min(row[i+1][0] for row in roots)
        if lo >= hi:
            return None, ("no certified common gap at", i, lo, hi)
        den = 1
        while True:
            q = sp.Rational(sp.floor(den*lo)+1, den)
            if q < hi:
                break
            den *= 2
        cuts.append(q)
    for p in ps:
        assert all((-1)**i * p.eval(q) > 0 for i, q in enumerate([0] + cuts))
        assert (-1)**p.degree() * p.LC() > 0
    movement = "".join("<" if b1 < a0 else ">" if b0 < a1 else "?"
                       for (a0,b0),(a1,b1) in zip(*roots))
    return cuts, movement

for r in range(6, 15):
    K = 1 << (r-1)
    h0, g0 = endpoint(r, False)
    h1, g1 = endpoint(r, True)
    if r == 6:
        for full, h, g in [(False,h0,g0), (True,h1,g1)]:
            counts, checked = audit_rank6(full)
            assert checked == g
            print("audit full =", full, "flat counts =", counts, "H ascending =", h)
    assert all((b-a) % K == 0 for a,b in zip(g0,g1))
    inc = tuple((b-a)//K for a,b in zip(g0,g1))
    cuts, info = separators(g0, g1)
    print("r =", r, "gamma0 =", g0, "increment per k =", inc)
    print("  common cuts for Gamma(-s):", cuts, "full vs initial root magnitudes:", info)
```
