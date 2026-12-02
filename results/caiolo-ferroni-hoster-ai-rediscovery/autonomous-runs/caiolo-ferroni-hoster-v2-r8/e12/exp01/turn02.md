```python
from pathlib import Path
from functools import cache
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

def points(m):
    while m:
        b = m & -m
        yield b.bit_length()
        m ^= b

def rebuild_catalogue():
    rows = [(0,)]
    for _ in range(4):
        rows = [r + tuple(v ^ b for v in r)
                for r in rows for b in range(1, 16) if b not in r]
    p = np.array(rows, dtype=np.uint8)
    rowid = {r.tobytes(): i for i, r in enumerate(p)}
    inv = np.array([rowid[r.tobytes()] for r in
                    p.argsort(axis=1).astype(np.uint8)], dtype=np.int32)

    def tabs(perms):
        t = np.zeros((len(perms), 4, 16), dtype=np.uint16)
        for j in range(4):
            for m in range(1, 16):
                b = m & -m
                t[:, j, m] = t[:, j, m ^ b] | (
                    np.uint16(1) << perms[:, 4*j+b.bit_length()-1].astype(np.uint16))
        return t

    def images(t, m):
        return np.bitwise_or.reduce([t[:, j, (m >> (4*j)) & 15] for j in range(4)])

    gl = tabs(p)
    tr = tabs(np.array([[t ^ v for v in range(16)] for t in range(16)], np.uint8))
    tmin = images(tr, np.arange(65536, dtype=np.uint32)).min(axis=0)
    treps, tsizes = np.unique(tmin, return_counts=True)
    ht = np.full(65536, -1, np.int32)
    trans = np.zeros(65536, np.int32)
    keys, masses = [], []
    for h in range(0, 65536, 2):
        if ht[h] >= 0:
            continue
        him = images(gl, h)
        hu, first = np.unique(him, return_index=True)
        ht[hu], trans[hu] = len(keys), inv[first]
        stab = gl[him == h]
        ac = np.full(65536, -1, np.int32)
        ms = np.zeros(65536, np.int64)
        for a, ts in zip(treps.tolist(), tsizes.tolist()):
            if ac[a] >= 0:
                continue
            au = np.unique(tmin[images(stab, a)])
            assert (ac[au] == -1).all()
            ac[au] = a
            ms[a] = 31 * len(hu) * len(au) * ts
        keys.append(ac[tmin].astype(np.uint16))
        masses.append(ms)
    ac, ms = np.stack(keys), np.stack(masses)

    split = np.zeros((4, 256, 31), np.uint32)
    for f in range(1, 32):
        i = f.bit_length()-1
        for j in range(4):
            for m in range(1, 256):
                b = m & -m
                v = 8*j + b.bit_length()
                u = (v & ((1 << i)-1)) | ((v >> (i+1)) << i)
                w = 1 << (u + 16*((v & f).bit_count() % 2)) if v <= 31 else 0
                split[j, m, f-1] = int(split[j, m ^ b, f-1]) | w

    def classify(raw):
        ks, ws = [], []
        for off in range(0, len(raw), 1024):
            s = raw[off:off+1024]
            v = np.bitwise_or.reduce([split[j, (s >> (8*j)) & 255] for j in range(4)])
            h, a = v & 65535, v >> 16
            typ, g = ht[h], trans[h]
            assert (typ >= 0).all()
            moved = np.bitwise_or.reduce([gl[g, j, (a >> (4*j)) & 15] for j in range(4)])
            k = (typ << 16) | ac[typ, moved].astype(np.int32)
            best = k.min(axis=1)
            freq = (k == best[:, None]).sum(axis=1)
            mass = ms[best >> 16, best & 65535]
            assert (mass % freq == 0).all()
            ks.append(best)
            ws.append(mass // freq)
        return np.concatenate(ks), np.concatenate(ws)

    R, W, D = {31: np.array([(1 << 31)-1], np.uint32)}, {31: np.array([1])}, {}
    for n in range(31, 0, -1):
        children = np.array([int(m) ^ (1 << (v-1)) for m in R[n]
                             for v in points(int(m))], np.uint32)
        raw, to_raw = np.unique(children, return_inverse=True)
        k, w = classify(raw)
        _, first, ids = np.unique(k, return_index=True, return_inverse=True)
        R[n-1], W[n-1] = raw[first], w[first]
        assert np.array_equal(w, W[n-1][ids])
        D[n] = ids[to_raw].reshape(-1, n)
    return R, W, D

path = Path("pg42-w9oada0o/catalogue.npz")
if path.is_file():
    with np.load(path, allow_pickle=False) as t:
        R = {n: t[f"R{n}"] for n in range(32)}
        W = {n: t[f"W{n}"].astype(np.int64) for n in range(32)}
        D = {n: t[f"D{n}"] for n in range(1, 32)}
else:
    R, W, D = rebuild_catalogue()
for n in range(32):
    assert int(W[n].sum()) == comb(31, n)

# All ambient subspaces, with bit v-1 representing nonzero column v.
spaces = {(1 << 31)-1}
for f in range(1, 32):
    plane = sum(1 << (v-1) for v in range(1, 32) if (v & f).bit_count() % 2 == 0)
    spaces |= {s & plane for s in spaces}
spaces = sorted(spaces, key=lambda s: (s.bit_count(), s))
dim = [(s.bit_count()+1).bit_length()-1 for s in spaces]
assert Counter(dim) == {0: 1, 1: 31, 2: 155, 3: 155, 4: 31, 5: 1}
above = [[j for j in range(i+1, len(spaces)) if s & spaces[j] == s]
         for i, s in enumerate(spaces)]

@cache
def minus_q_times(g, h):
    # -Q_g h, coefficients ascending, using a sliding sum.
    assert g > 0
    a, run = [], 0
    sign = (-1)**(g+1)
    for i in range(len(h)+g):
        if i < len(h):
            run += h[i]
        if i > g:
            run -= h[i-g-1]
        a.append(sign * run)
    return tuple(a)

def solve_interval(r, terms):
    if not r:
        return (1,)
    a = [0]*r + [(-1)**r]
    for g, h, count in terms:
        for i, c in enumerate(minus_q_times(g, h)):
            a[i] += count*c
    assert a.pop() == 0
    assert a == a[::-1] and min(a) > 0
    return tuple(a)

def primal(m):
    # The first subspace inducing a given intersection is its span.
    span = {}
    for i, s in enumerate(spaces):
        span.setdefault(m & s, i)
    r = dim[span[m]]
    h = {}
    for i in sorted(span.values(), reverse=True):
        h[i] = solve_interval(r-dim[i], ((dim[j]-dim[i], h[j], 1)
                              for j in above[i] if j in h))
    return r, h[0]

P, rk = {}, {}
for n in range(32):
    data = [primal(int(m)) for m in R[n]]
    rk[n] = [r for r, h in data]
    P[n] = [h for r, h in data]

# A[n,k][i,j] counts actual k-subsets of the representative i having type j.
A = {}
for n in range(32):
    A[n,n] = np.eye(len(R[n]), dtype=np.int64)
    for k in range(n):
        total = np.zeros((len(R[n]), len(R[k])), dtype=np.int64)
        for e in range(n):
            total += A[n-1,k][D[n][:,e]]
        assert (total % (n-k) == 0).all()
        a = A[n,k] = total // (n-k)
        assert (a.sum(axis=1) == comb(n,k)).all()
        assert np.array_equal(W[n] @ a, W[k]*comb(31-k,n-k))

dual = {0: [(1,)]}
cyclic = {0: np.array([True])}
for n in range(1, 32):
    dual[n], cy = [], []
    for i, r in enumerate(rk[n]):
        d = n-r
        coloop_children = [j for j in D[n][i].tolist() if rk[n-1][j] < r]
        cy.append(not coloop_children)
        if coloop_children:
            pols = {dual[n-1][j] for j in coloop_children}
            assert len(pols) == 1
            h = pols.pop()
        else:
            def terms():
                for k in range(n):
                    row = A[n,k][i]
                    for j in np.flatnonzero((row != 0) & cyclic[k]).tolist():
                        g = d - (k-rk[k][j])
                        yield g, dual[k][j], int(row[j])
            h = solve_interval(d, terms())
        assert len(h) == max(1, d)
        dual[n].append(h)
    cyclic[n] = np.array(cy)

@cache
def gamma(h):
    a = list(h)
    d = len(a)-1
    out = []
    for j in range(d//2+1):
        c = a[j]
        out.append(c)
        for i in range(d-2*j+1):
            a[j+i] -= c*comb(d-2*j, i)
    assert not any(a) and min(out) >= 0 and out[0] > 0
    while out[-1] == 0:
        out.pop()
    return tuple(out)

z = sp.Symbol("z")

def variations(seq):
    s = [1 if a > 0 else -1 for a in seq if a != 0]
    return sum(a != b for a,b in zip(s, s[1:]))

@cache
def certificate(g):
    f = sp.Poly.from_list(list(reversed(g)), gens=z, domain=sp.ZZ)
    _, factors = f.sqf_list()
    result = []
    for p, mult in factors:
        seq = [p, p.diff()]
        while seq[-1].degree() > 0:
            b = seq[-1]
            # Positive divisor leading coefficient makes prem a POSITIVE
            # multiple of the rational remainder, preserving Sturm signs.
            rem = -seq[-2].prem(b if b.LC() > 0 else -b)
            assert not rem.is_zero
            seq.append(rem.primitive()[1])
        vm = variations([s.LC() * (-1)**s.degree() for s in seq])
        v0 = variations([s.TC() for s in seq])
        vp = variations([s.LC() for s in seq])
        result.append((mult, p.degree(), vm, v0, vp))
    assert sum(m*d for m,d,_,_,_ in result) == len(g)-1
    return tuple(result)

counts, labels, distinct = [], [], [set(), set()]
repeated, negcounts, residual = [0,0], [0,0], [Counter(), Counter()]
best = [None, None]
bad = []
for n in range(32):
    idx = [i for i,r in enumerate(rk[n]) if r == 5]
    counts.append(len(idx))
    labels.append(sum(int(W[n][i]) for i in idx))
    for i in idx:
        for side, (r,h) in enumerate(((5, P[n][i]), (n-5, dual[n][i]))):
            g = gamma(h)
            cert = certificate(g)
            distinct[side].add(g)
            repeated[side] += int(any(m > 1 for m,d,vm,v0,vp in cert))
            negcounts[side] += sum(m*(vm-v0) for m,d,vm,v0,vp in cert)
            residual[side][max(0,r-1)-2*(len(g)-1)] += 1
            if any(vm-v0 != d or v0-vp != 0 for m,d,vm,v0,vp in cert):
                bad.append((side,n,int(R[n][i]),g,h,cert))
            if len(g) == 3:
                ratio = Fraction(g[1]**2, g[0]*g[2])
                rec = (ratio, n, int(R[n][i]), g)
                if best[side] is None or rec < best[side]:
                    best[side] = rec

print("Spanning orbit counts n=0..31:", counts)
print("Spanning orbit total and labeled total:", sum(counts), sum(labels))
print("Independent labeled total via subspace Mobius inversion:",
      sum(dim.count(j)*(-1)**(5-j)*2**comb(5-j,2)*2**(2**j-1) for j in range(6)))
assert sum(labels) == sum(dim.count(j)*(-1)**(5-j)*2**comb(5-j,2)*2**(2**j-1)
                          for j in range(6))
print("Every deletion-table restriction count passed both mass checks.")
for side, name in enumerate(("primal","dual")):
    print(name, "distinct Gamma:", len(distinct[side]),
          "negative Gamma roots with multiplicity over orbits:", negcounts[side],
          "orbits with repeated Gamma roots:", repeated[side],
          "multiplicities of -1 in H* (multiplicity:orbit count):", dict(residual[side]))
    if best[side]:
        ratio,n,m,g = best[side]
        print(name, "minimum b^2/(ac) among quadratic Gamma:", ratio,
              "n:", n, "columns:", list(points(m)), "Gamma:", g,
              "discriminant:", g[1]**2-4*g[0]*g[2])
for name,h in (("PG(4,2)",P[31][0]), ("PG(4,2) matroid dual",dual[31][0])):
    g = gamma(h)
    print(name, "Gamma ascending:", g, "square-free Sturm certificate:", certificate(g))
print("Failures requiring independent flat-lattice audit:", len(bad))
for side,n,m,g,h,cert in bad[:5]:
    print(("primal","dual")[side], "columns", list(points(m)), "Gamma", g,
          "H* ascending", h, "factor multiplicity/degree/V(-inf)/V(0)/V(+inf)", cert)
```
