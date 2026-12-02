```python
from math import comb
from itertools import product
import numpy as np
import sympy as sp

x = sp.Symbol("x")
schedules = {"A": (12, 5, 10, 3), "B": (12, 5, 3, 10)}

def capacities(schedule):
    f = []
    for D in range(64):
        J, C = D & 15, D >> 4
        b, c = J.bit_count(), C.bit_count()
        v = 4 if J == schedule[C] else (0, 2, 3, 4, 4)[b]
        f.append(v + (2-c)*b + (0, 5, 9)[c])
    assert f[0] == 0 and f[-1] == 13
    assert all(f[a] <= f[a|b] and f[a]+f[b] >= f[a&b]+f[a|b]
               for a in range(64) for b in range(64))
    return f

def gamma(h):
    s = len(h)-1
    assert h == h[::-1]
    g = []
    for j in range(s//2+1):
        g.append(h[j] - sum(g[i]*comb(s-2*i, j-i) for i in range(j)))
    return tuple(g)

def unpack(value, B, r):
    h = []
    for _ in range(r):
        value, c = divmod(value, B)
        if c > B//2:
            value, c = value+1, c-B
        h.append(c)
    assert value == 0
    return h

def binom(n, i):
    return comb(n, i) if 0 <= i <= n else 0

def region(f, k, m5, m6):
    # m_i=min(n_i,5+k): m_i<5+k means a single size; m_i=5+k
    # means every size n_i=m_i+t_i, t_i>=0.
    m = (4, 4, 4, 4, m5, m6)
    g = [0] + [v+k for v in f[1:]]
    shape = tuple(v+1 for v in m)
    u = np.ogrid[tuple(slice(0, d) for d in shape)]
    rk = sum(u).copy()
    full = np.zeros(shape, dtype=np.uint8)
    for i in range(6):
        full |= (u[i] == m[i]).astype(np.uint8) << i
    def bound(D):
        return g[D] + sum(u[i] for i in range(6) if not (D >> i) & 1)
    for D in range(1, 64):
        np.minimum(rk, bound(D), out=rk)
    flat = np.ones(shape, dtype=bool)
    for D in range(1, 64):
        flat &= (bound(D) != rk) | ((full & D) == D)
    r = int(rk.flat[-1])
    assert r == 13+k

    # Bottom row U of A^{-1}, per labelled ending flat. For each
    # control axis, indices 0..m_i-1 mean partial occupancy. Index
    # m_i+a means full occupancy, coefficient of binom(n_i,a).
    for axis in (4, 5):
        d = m[axis]
        idx = list(range(d)) + [d]*d
        rk = rk.take(idx, axis=axis)
        flat = flat.take(idx, axis=axis)
    I = [np.flatnonzero((flat & (rk == j)).ravel()) for j in range(r+1)]
    assert I[0].tolist() == [0]
    shape = rk.shape
    # At n_i=m_i each raw binomial weight is >=1. Even before
    # cancellations, each coefficient is bounded by (4*sum(m))**r:
    # at most sum(m)**r maximal chains, 2**r subchains per maximal
    # chain, and coefficient norm <=2**r per chain.
    B = 1 << (r*(4*sum(m)).bit_length()+2)
    A = [(-1)**d * ((B**(d+1)-1)//(B-1)) for d in range(r+1)]
    p = np.zeros(rk.size, dtype=object)
    p[0] = 1
    H = np.zeros((m5, m6), dtype=object)
    for j in range(r+1):
        z = np.zeros(shape, dtype=object)
        z.ravel()[I[j]] = p[I[j]]
        for axis in range(6):
            a = np.moveaxis(z, axis, 0)
            d = m[axis]
            if axis >= 4:
                # A partial lower flat of occupancy b sits in a full
                # block in binom(n_i,b) ways. A full-to-full step
                # preserves the binomial index. Partial-to-partial
                # counts are ordinary lower binomial transforms.
                a[d:] += a[:d]
                stop = d
            else:
                stop = d+1
            for hi in reversed(range(1, stop)):
                for lo in range(hi):
                    a[hi] += comb(hi, lo)*a[lo]
        H += (-B)**(r-j)*z[-1, -1, -1, -1, m5:, m6:]
        zz = z.ravel()
        for h in range(j+1, r+1):
            p[I[h]] -= A[h-j]*zz[I[h]]

    raw = np.array([[unpack(int(v), B, r) for v in row] for row in H], dtype=object)
    # Vandermonde shifts to binom(t_i,a); for a fixed-size axis,
    # evaluate instead of shifting.
    def shift(d):
        return np.array([[binom(d, b-a) for b in range(d)]
                         for a in range(d if d == 5+k else 1)], dtype=object)
    L, R = shift(m5), shift(m6)
    shifted = np.stack([L @ raw[:, :, i] @ R.T for i in range(r)], axis=-1)
    return {(i, j): gamma(shifted[i, j].tolist())
            for i, j in np.ndindex(shifted.shape[:2])}

def evaluate(table, m5, m6, n5, n6, s):
    g = [sum(binom(n5-m5, a)*binom(n6-m6, b)*v[i]
             for (a, b), v in table.items()) for i in range(s//2+1)]
    return [sum(c*binom(s-2*i, j-i) for i, c in enumerate(g)) for j in range(s+1)]

def sturm(h):
    p = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
    assert p.TC() != 0
    q = p.sqf_part()
    seq = [q, q.diff().primitive()[1]]
    while seq[-1].degree() > 0:
        b = seq[-1]
        rem = -seq[-2].prem(b if b.LC() > 0 else -b)
        assert not rem.is_zero
        seq.append(rem.primitive()[1])
    def var(seq):
        signs = [v > 0 for v in map(int, seq) if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return q.degree(), var(p.LC()*(-1)**p.degree() for p in seq), var(p.TC() for p in seq)

def boolean_intervals(r):
    h = [1]
    for n in range(2, r+1):
        h = [((j+1)*h[j] if j < len(h) else 0)
             + ((n-j)*h[j-1] if j else 0) for j in range(n)]
    c = gamma(h)
    p = sp.Poly.from_list([(-1)**i*c[i] for i in reversed(range(len(c)))], x)
    D = 2**32
    roots = p.intervals(eps=sp.Rational(1, 2**64))
    lowers = []
    for (a, b), mult in roots:
        L = int(sp.floor((a+b)*D/2))
        assert mult == 1 and L > 0 and p.eval(sp.Rational(L,D))*p.eval(sp.Rational(L+1,D)) < 0
        lowers.append(L)
    assert len(lowers) == (r-1)//2 and all(a+1 < b for a,b in zip(lowers,lowers[1:]))
    return D, lowers

def lower_bound(c, L, D, sign):
    m = len(c)-1
    coef = [v*sign*(-1)**i for i,v in enumerate(c)]
    return sum(v*(L if v >= 0 else L+1)**i*D**(m-i) for i,v in enumerate(coef))

Fs = {name: capacities(order) for name, order in schedules.items()}
known_endpoints = [
    [(5072841,3757277005582956), (153627259,95149734102199720)],
    [(5176487,47792380874202537), (289019041,2208085785021313606)],
    [(4452437,657885034080084435), (435232475,52780782952881362557)]]
for k in range(3):
    cap, r, s = 5+k, 13+k, 12+k
    tables = {}
    for name in schedules:
        for i,j in product(range(5,cap+1), repeat=2):
            tables[name,i,j] = region(Fs[name], k, i, j)
    same = all(tables["A",i,j] == tables["B",i,j]
               for i,j in product(range(5,cap+1), repeat=2))
    symmetric = all(v == tables[name,j,i][b,a]
                    for (name,i,j), t in tables.items() for (a,b),v in t.items())
    print("k", k, "regions", len(tables), "coefficientwise schedules equal", same,
          "coefficientwise control-exchange symmetry", symmetric, flush=True)

    for name in schedules:
        for ix,(n5,n6) in enumerate([(5,5),(6,11),(9,17)]):
            i,j = min(cap,n5), min(cap,n6)
            h = evaluate(tables[name,i,j], i,j,n5,n6,s)
            if ix < 2:
                assert (h[0], h[s//2]) == known_endpoints[k][ix]
            else:
                print(name, (n5,n6), "k", k, "H through middle", h[:s//2+1],
                      "Sturm", sturm(h), flush=True)

    D, lows = boolean_intervals(r)
    nonzero = [(key, ab, c) for key,t in tables.items() for ab,c in t.items() if any(c)]
    assert all(any(t[0,0]) for t in tables.values())
    ends = [min(c[j] for _,_,c in nonzero) for j in (0,-1)]
    mins = [min(lower_bound(c, L, D, (-1)**i) for _,_,c in nonzero)
            for i,L in enumerate(lows)]
    strict_base = all(t[0,0][0] > 0 and t[0,0][-1] > 0 and
                      all(lower_bound(t[0,0],L,D,(-1)**i) > 0 for i,L in enumerate(lows))
                      for t in tables.values())
    print("nonzero shifted coefficients", len(nonzero), "endpoint minima", ends,
          "Boolean root lower numerators /", D, lows, "minimum signed bounds", mins,
          "strict base", strict_base, flush=True)
    if min(ends+mins) >= 0 and strict_base:
        print("ALL CONTROL SIZES CERTIFIED k", k,
              "Boolean gamma roots strictly alternate with switch gamma roots", flush=True)
    else:
        # A failed Boolean separator is not a failed root count. Search
        # exact rational common separators, requiring strict order zero.
        m = s//2
        grid = sorted({sp.Rational(a,64)*sp.Rational(2)**e
                       for e in range(-r-3,10) for a in range(64,128)})
        separators = []
        for z in grid:
            sign = (-1)**(1+len(separators))
            n,d = int(z.p), int(z.q)
            powers = [sign*(-n)**i*d**(m-i) for i in range(m+1)]
            values = [(ab,sum(p*v for p,v in zip(powers,c))) for _,ab,c in nonzero]
            if all(v >= 0 and (ab != (0,0) or v > 0) for ab,v in values):
                separators.append(z)
                if len(separators) == m-1:
                    break
        print("rational common separators", separators, "needed", m-1, flush=True)
```
