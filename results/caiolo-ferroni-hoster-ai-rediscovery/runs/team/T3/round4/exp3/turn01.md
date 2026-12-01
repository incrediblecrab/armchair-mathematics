```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

n, r = 15, 11
N = 1 << n
masks = np.arange(N, dtype=np.int32)
pc = np.array([i.bit_count() for i in range(N)], dtype=np.int8)
chords = ((masks >> 4) & 1) | ((masks >> 10) << 1)
log2count = np.full(17, -100, dtype=np.int16)
for k in range(5):
    log2count[1 << k] = k

# Coordinate order: outer edge 4, then inner edges 0,...,4; bit 0 first.
rows = [(u, v) for u in range(1, 64, 2) for v in range(2, 64, 2)
        if not (u.bit_count() % 2 or v.bit_count() % 2 or u & (v & -v))]
assert len(rows) == 120

def rowstr(u):
    return format(u, "06b")[::-1]

def graph_cycles(s):
    edges = ([(i, (i+1) % 5) for i in range(5)] +
             [(i, 5+i) for i in range(5)] +
             [(5+i, 5+(i+s) % 5) for i in range(5)])
    boundary = np.zeros(N, dtype=np.int16)
    for i, (a, b) in enumerate(edges):
        h = 1 << i
        boundary[h:2*h] = boundary[:h] ^ ((1 << a) | (1 << b))
    cycles = masks[boundary == 0]
    assert len(cycles) == len(set(chords[cycles])) == 64
    return cycles

def zeta(A):
    for i in range(n):
        h = 1 << i
        z = A.reshape(-1, 2, h, A.shape[1])
        z[:, 1] += z[:, 0]

def lattice(cycles, u, v):
    c = chords[cycles]
    words = cycles[((pc[c & u] | pc[c & v]) & 1) == 0]
    assert len(words) == 16
    rims = 31 | (31 << 10)
    assert set(map(int, words[(words & rims) == words])) == {0, rims}
    counts = np.zeros((N, 1), dtype=np.uint8)
    counts[words, 0] = 1
    zeta(counts)
    nullity = log2count[counts[:, 0]]
    assert nullity.min() == 0 and nullity.max() == 4
    ranks = pc - nullity
    assert ranks[-1] == r
    flat = np.ones(N, dtype=bool)
    for i in range(n):
        h = 1 << i
        z = ranks.reshape(-1, 2, h)
        flat.reshape(-1, 2, h)[:, 0] &= z[:, 0] < z[:, 1]
    layers = [masks[flat & (ranks == i)] for i in range(r+1)]
    mu = int((1 - 2*(pc[ranks == r] & 1)).sum())
    return layers, (-1)**r * mu

def dual_chow(layers):
    # For rank j, D[j] accumulates coefficient differences of F*_{0,W}.
    D = [np.zeros((len(L), j+2), dtype=np.int64) for j, L in enumerate(layers)]
    assert layers[0].tolist() == [0] and layers[-1].tolist() == [N-1]
    D[0][0] = [1, -1]
    totals, mass = [], 0
    for i, L in enumerate(layers):
        F = D[i].cumsum(axis=1)
        assert not F[:, -1].any()
        F = F[:, :-1]
        assert F.min() >= 0 and np.array_equal(F, F[:, ::-1])
        assert int(F.max()) * len(L) < 2**63
        T = list(map(int, F.sum(axis=0)))
        totals.append(T)
        mass += sum(T)
        assert 32*mass < 2**63  # bounds all subsequent zeta and difference sums from these layers
        if i == r:
            break
        Z = np.zeros((N, i+1), dtype=np.int64)
        Z[L] = F
        zeta(Z)
        for j in range(i+1, r+1):
            gap = j-i
            B = Z[layers[j]]
            if gap % 2 == 0:
                B = -B
            D[j][:, :i+1] += B
            D[j][:, gap+1:] -= B
    H, xH = [0]*(r+1), [0]*(r+1)
    for i, T in enumerate(totals):
        gap = r-i
        for k, a in enumerate(T):
            b = (-1)**gap * a
            H[gap+k] += b
            xH[k] += b
    assert H[-1] == 0 and xH == [0] + H[:-1] and H[:-1] == H[:-1][::-1]
    return tuple(H[:-1])

x = sp.Symbol("x")
def variations(signs):
    nonzero = [s for s in signs if s]
    return sum(a != b for a, b in zip(nonzero, nonzero[1:]))

@lru_cache(None)
def sturm(H):
    P = sp.Poly.from_list(list(reversed(H)), x, domain=sp.QQ)
    Q = P.exquo(P.gcd(P.diff())).primitive()[1]
    seq = [Q, Q.diff()]
    while True:
        t = -seq[-2].rem(seq[-1])
        if t.is_zero:
            break
        seq.append(t.primitive()[1])
    assert seq[-1].degree() == 0
    plus = [int(sp.sign(p.LC())) for p in seq]
    minus = [a*(-1)**p.degree() for a, p in zip(plus, seq)]
    zero = [int(sp.sign(p.TC())) for p in seq]
    return Q.degree(), variations(minus), variations(zero), variations(plus)

def gamma(H):
    g = []
    for i in range(6):
        g.append(H[i] - sum(a*comb(10-2*j, i-j) for j, a in enumerate(g)))
    return tuple(g)

data = []
for s in (1, 2):
    cycles = graph_cycles(s)
    host = []
    for u, v in rows:
        L, mu_abs = lattice(cycles, u, v)
        H = dual_chow(L)
        assert H[0] == mu_abs and min(H) > 0
        test = sturm(H)
        item = (s, rowstr(u), rowstr(v), H, gamma(H), test)
        host.append(item)
        deg, vm, vz, vp = test
        if vm-vz != deg:
            print("HIT", item, flush=True)
    data.extend(host)
    print("HOST", s, "count", len(host), "distinct H", len({a[3] for a in host}),
          "histogram (deg Q,V(-inf),V(0),V(+inf))", dict(Counter(a[5] for a in host)),
          "example (s,rows,H ascending,gamma ascending,Sturm)", host[0], flush=True)

gs = sorted({a[4] for a in data})
print("Distinct H across both:", len(gs))
print("Gamma coefficient ranges:", [(min(col), max(col)) for col in zip(*gs)])

# Seek a common exact sign certificate for all the quintics, not just individual Sturm counts.
grid = sorted({Fraction(b, a) for a in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048)
               for b in (1, 2, 3, 4, 5, 6, 7, 8, 12, 16, 24, 32, 48, 64, 128, 256)})
previous = Fraction(0)
witnesses = []
for sign in (-1, 1, -1, 1):
    options = []
    for f in grid:
        if f <= previous:
            continue
        p, q = -f.numerator, f.denominator
        margin = min(sign * sum(c*p**j*q**(5-j) for j, c in enumerate(g)) for g in gs)
        if margin > 0:
            options.append((f, margin))
        elif options:
            break
    if not options:
        break
    previous, margin = min(options, key=lambda a: (max(a[0].numerator, a[0].denominator),
                                                    a[0].denominator))
    witnesses.append((str(-previous), sign, margin))
print("Common gamma witnesses (t, sign, minimum sign*den(t)^5*G(t)):", witnesses)
```
