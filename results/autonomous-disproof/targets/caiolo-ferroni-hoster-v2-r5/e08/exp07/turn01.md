```python
import itertools as it
import math
import numpy as np
import sympy as sp

t = sp.Symbol("t")
perms = list(it.permutations(range(4)))
placements = set(it.combinations(range(16), 4))
cases = [((), 1)]
for D in [(0, 5, 10, 15), (0, 1, 4, 5), (0, 1, 2, 3)] + sorted(placements):
    if D not in placements:
        continue
    orbit = set()
    for p in perms:
        for q in perms:
            cells = [(p[a // 4], q[a % 4]) for a in D]
            orbit.add(tuple(sorted(4*i+j for i, j in cells)))
            orbit.add(tuple(sorted(4*j+i for i, j in cells)))
    assert orbit <= placements
    placements -= orbit
    cases.append((D, len(orbit)))
assert not placements and sum(m for _, m in cases[1:]) == math.comb(16, 4)
print("four-edge orbits:", len(cases)-1, flush=True)

colors = np.array(list(it.product((-1, 0, 1), repeat=8)), dtype=np.int8)
pop8 = np.array([i.bit_count() for i in range(256)], dtype=np.int8)
log3 = np.full(3**8+1, -1, dtype=np.int8)
log3[[3**i for i in range(9)]] = np.arange(9)
limit = (1 << 63)-1

def absbound(v):
    return max(abs(int(v.min())), abs(int(v.max())))

def compute(D):
    edges = [(i//4, 4+i%4, 1) for i in range(16)]
    edges += [(i//4, 4+i%4, -1) for i in D]
    n = len(edges)
    N = 1 << n
    masks = np.arange(N, dtype=np.int32)
    satisfied = np.zeros(len(colors), dtype=np.int32)
    for j, (a, b, s) in enumerate(edges):
        satisfied |= (colors[:, a] == s*colors[:, b]).astype(np.int32) << j
    counts = np.bincount(satisfied, minlength=N).astype(np.int32)
    for j in range(n):
        v = counts.reshape(-1, 2, 1 << j)
        v[:, 0] += v[:, 1]
    # Each balanced component, including an isolate, admits three colors;
    # every unbalanced component forces zero. Thus counts[T] = 3**b(T).
    bal = log3[counts]
    assert bal.min() == 0 or not D
    assert np.all(bal >= 0) and bal[0] == 8 and bal[-1] == (not D)
    size = pop8[masks & 255] + pop8[(masks >> 8) & 255] + pop8[masks >> 16]
    rank = size + bal[-1] - bal[::-1]
    r = int(rank[-1])
    cl = masks.copy()
    for j in range(n):
        bit = 1 << j
        c, v = cl.reshape(-1, 2, bit), rank.reshape(-1, 2, bit)
        c[:, 0] |= (v[:, 0] == v[:, 1]).astype(np.int32) << j
    assert np.array_equal(cl[cl], cl) and np.array_equal(rank[cl], rank)
    flats = masks[cl == masks]
    assert flats[0] == 0 and flats[-1] == N-1
    idx = np.full(N, -1, dtype=np.int32)
    idx[flats] = np.arange(len(flats), dtype=np.int32)

    # A_j consists of covers labelled j = min(G\F). Sort by target
    # so that every multiplication by A_j is an exact grouped sum.
    covers = []
    for j in range(n):
        bit = 1 << j
        f = flats[(flats & bit) == 0]
        g = cl[f | bit]
        keep = ((g ^ f) & (bit-1)) == 0
        f, g = f[keep], g[keep]
        assert np.all(rank[g] == rank[f]+1)
        order = np.argsort(g, kind="stable")
        src, dst = idx[f[order]], idx[g[order]]
        targets, starts, fan = np.unique(dst, return_index=True, return_counts=True)
        covers.append((src, targets, starts, int(fan.max())))

    # K = (chi^rev)^sgn, B = K^-1 = mu^sgn (zeta^rev)^sgn.
    # (x-1)*bar(K) = K-xI, so H* = ((1-x)I + xH*)B.
    # On a geometric lattice there is one increasing chain per interval:
    # mu^sgn = product_desc(I+A_j);
    # (zeta^rev)^sgn = product_asc(I-x A_j).
    delta = np.zeros(len(flats), dtype=np.int64)
    delta[0] = 1
    prev_h = delta
    cache = [np.zeros_like(delta) for _ in covers]
    h = []
    for k in range(r+1):
        u = delta.copy() if k == 0 else prev_h.copy()
        if k == 1:
            u -= delta
        for src, dst, starts, fan in reversed(covers):
            assert (1+fan)*absbound(u) <= limit
            u[dst] += np.add.reduceat(u[src], starts)
        for j, (src, dst, starts, fan) in enumerate(covers):
            old = cache[j][src]
            assert absbound(u) + fan*absbound(old) <= limit
            cache[j][:] = u
            u[dst] -= np.add.reduceat(old, starts)
        assert np.all(u >= 0)
        h.append(int(u[-1]))
        prev_h = u
    assert h.pop() == 0 and h == h[::-1] and h[0] > 0
    d = r-1
    gamma = []
    for i in range(d//2+1):
        gamma.append(h[i] - sum(g*math.comb(d-2*j, i-j)
                                for j, g in enumerate(gamma)))
    rebuilt = [sum(g*math.comb(d-2*j, i-j) for j, g in enumerate(gamma)
                   if 0 <= i-j <= d-2*j) for i in range(d+1)]
    assert rebuilt == h
    return r, len(flats), h, gamma

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(P):
    Q = P.sqf_part()
    chain = Q.sturm()
    minus = [sp.sign(f.LC())*(-1)**f.degree() for f in chain]
    zero = [sp.sign(f.eval(0)) for f in chain]
    return Q.degree(), variations(minus), variations(zero)

polys = []
for D, mult in cases:
    r, nf, h, g = compute(D)
    P = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ)
    H = sp.Poly.from_list(h[::-1], t, domain=sp.ZZ)
    sc, sh = sturm(P), sturm(H)
    print("D(row-major 0..15)", D, "orbit", mult, "rank", r, "flats", nf,
          "gamma", g, "Sturm(sqf-degree,V(-inf),V(0)) gamma/H", sc, sh,
          flush=True)
    if not D:
        assert g == [1071, 227757, 3296135, 6771618, 1165297]
    else:
        assert r == 12
        polys.append(P)
    if sh[1]-sh[2] != sh[0]:
        print("FAILURE: H ascending", h, "exact real isolators", H.intervals(),
              flush=True)

if all(sturm(p) == (5, 5, 0) for p in polys):
    brackets = [[ab for ab, m in p.intervals(eps=sp.Rational(1, 10**8))]
                for p in polys]
    separators = []
    for k in range(4):
        a = max(b[k][1] for b in brackets)
        b = min(b[k+1][0] for b in brackets)
        if a >= b:
            break
        for q in range(1, 100000):
            c = sp.Rational(sp.floor(a*q)+1, q)
            if c < b:
                separators.append(c)
                break
    if len(separators) == 4:
        print("Common separators", separators)
        for z in separators + [sp.S.Zero]:
            vals = [p.eval(z)*sp.denom(z)**5 for p in polys]
            print("t", z, "range of denominator-cleared evaluations",
                  min(vals), max(vals))
```
