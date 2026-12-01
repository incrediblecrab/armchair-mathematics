```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np
import sympy as sp

n, q = 15, 101
N, E = 1 << n, (1 << n) - 1
masks = np.arange(N, dtype=np.int32)
size = np.array([i.bit_count() for i in range(N)], dtype=np.int8)
inv = np.array([0] + [pow(i, -1, q) for i in range(1, q)], dtype=np.int64)
cross = list(product(range(3), range(3, 6)))
fixed = cross + [(0, 6), (3, 6), (1, 6), (4, 6)]
braces = list(combinations(list(combinations(range(3), 2)) +
                           list(combinations(range(3, 6), 2)), 2))
switches = list(product((0, 1), (0, 3), (0, 3)))
z = sp.Symbol("z")

def matrix(s, pair):
    u, v, w = s
    points = [(i, i*i) for i in range(5)] + [(5, 25+u), (2+v+w, 6+3*v+5*w)]
    a = np.zeros((14, n), dtype=np.int64)
    for k, (i, j) in enumerate(fixed + list(pair)):
        for t in (0, 1):
            h = points[i][t] - points[j][t]
            a[2*i+t, k], a[2*j+t, k] = h, -h
    return a % q

@lru_cache(None)
def minors(d):
    I = np.array(list(combinations(range(n), d)), dtype=np.int32)
    return I, (1 << I).sum(axis=1)

def subset_ranks(a):
    # Enumerate primal bases as complements of nonsingular dual minors.
    b = a.copy()
    piv = []
    for j in range(n):
        k = len(piv)
        nz = np.flatnonzero(b[k:, j])
        if not len(nz):
            continue
        i = k + nz[0]
        b[[k, i]] = b[[i, k]]
        row = b[k] * inv[b[k, j]] % q
        b = (b - b[:, j, None] * row) % q
        b[k] = row
        piv.append(j)
    r = len(piv)
    free = sorted(set(range(n)) - set(piv))
    d = len(free)
    D = np.zeros((d, n), dtype=np.int64)
    D[:, free] = np.eye(d, dtype=np.int64)
    D[:, piv] = -b[:r, free].T % q
    assert not np.any(a @ D.T % q)
    I, bits = minors(d)
    m = D[:, I].transpose(1, 0, 2).copy()
    ids = np.arange(len(I))
    ok = np.ones(len(I), dtype=bool)
    for j in range(d):
        h = j + (m[:, j:, j] != 0).argmax(axis=1)
        m[ids, j], m[ids, h] = m[ids, h].copy(), m[ids, j].copy()
        p = m[:, j, j]
        ok &= p != 0
        mult = m[:, j+1:, j] * inv[p, None] % q
        m[:, j+1:, :] = (m[:, j+1:, :] - mult[:, :, None]*m[:, j:j+1, :]) % q
    independent = np.zeros(N, dtype=bool)
    independent[E ^ bits[ok]] = True
    for j in range(n):
        v = independent.reshape(-1, 2, 1 << j)
        v[:, 0] |= v[:, 1]
    rank = np.where(independent, size, np.int8(0))
    for j in range(n):
        v = rank.reshape(-1, 2, 1 << j)
        np.maximum(v[:, 1], v[:, 0], out=v[:, 1])
    assert rank[E] == r
    return rank

def gamma(rank):
    r = int(rank[E])
    d = (r-1)//2
    cl = masks.copy()
    for j in range(n):
        v = rank.reshape(-1, 2, 1 << j)
        cl.reshape(-1, 2, 1 << j)[:, 0] |= (1 << j) * (v[:, 0] == v[:, 1])
    flats = masks[cl == masks]
    levels = [flats[rank[flats] == k] for k in range(r+1)]
    assert levels[0].tolist() == [0] and levels[r].tolist() == [E]
    idx = np.empty(N, dtype=np.int32)
    # Theorem 4.9 via the minimum-new-element EL-labeling. Count chains
    # by last label and whether the last comparison was an ascent.
    # A label sequence uniquely determines its chain; even 15! fits int64.
    D = np.zeros((1, n+1, d+1), dtype=np.int64)
    A = np.zeros_like(D)
    D[0, n, 0] = 1
    for k in range(r):
        F, G = levels[k:k+2]
        idx[G] = np.arange(len(G))
        T = np.zeros((len(G), n+1, d+1), dtype=np.int64)
        U = np.zeros_like(T)
        greater = (D+A).sum(axis=1)
        less = np.zeros_like(greater)
        for j in range(n):
            greater -= D[:, j] + A[:, j]
            bit = 1 << j
            upper = cl[F | bit]
            src = np.flatnonzero(((upper ^ F) & (2*bit-1)) == bit)
            dst = idx[upper[src]]
            np.add.at(T[:, j], dst, greater[src])
            if k < r-1:
                np.add.at(U[:, j, 1:], dst, less[src, :-1])
            less += D[:, j]
        D, A = T, U
    g = tuple(map(int, D.sum(axis=(0, 1))))
    # Independent constant-term check by the subset characteristic polynomial.
    assert g[0] == (-1)**r * sum(1 if int(k)%2 == 0 else -1 for k in size[rank == r])
    assert min(g) > 0
    return g, len(flats)

def expanded(g, r):
    p = r-1
    return tuple(sum(a*comb(p-2*j, k-j) for j, a in enumerate(g)
                     if 0 <= k-j <= p-2*j) for k in range(p+1))

@lru_cache(None)
def certify(g):
    P = sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ)
    Q = P.sqf_part()
    chain = Q.sturm()
    def variations(values):
        s = [sp.sign(v) for v in values if v != 0]
        return sum(a != b for a, b in zip(s, s[1:]))
    v = (variations([f.LC()*(-1)**f.degree() for f in chain]),
         variations([f.eval(0) for f in chain]))
    intervals = tuple((a, b) for ((a, b), m) in Q.intervals(eps=sp.Rational(1, 10**8)))
    return Q.degree(), v, intervals

records = {}
for s in switches:
    for pair in braces:
        ranks = subset_ranks(matrix(s, pair))
        tri03 = (1 << 0) | (1 << 9) | (1 << 10)
        tri14 = (1 << 4) | (1 << 11) | (1 << 12)
        assert tuple(map(int, ranks[[511, tri03, tri14]])) == (
            8 + int(s[0] != 0), 2 + int(s[2] != 0), 2 + int(s[1] != 0))
        g, nf = gamma(ranks)
        r = int(ranks[E])
        records[s, pair] = (g, r, nf)
        d, v, _ = certify(g)
        if v[0]-v[1] < d:
            print("DEFICIT", s, pair, "rank", r, "g", g, "expanded H*", expanded(g,r),
                  "squarefree degree and variations", d, v, flush=True)
    rows = [records[s, b] for b in braces]
    print("switch", s, "distinct", len(set(x[0] for x in rows)),
          "flats range", (min(x[2] for x in rows), max(x[2] for x in rows)),
          "constant range", (min(x[0][0] for x in rows), max(x[0][0] for x in rows)), flush=True)

gs = {row[0] for row in records.values()}
print("cases", len(records), "distinct g", len(gs),
      "rank, degree, squarefree degree, variations:",
      Counter((r, len(g)-1, *certify(g)[:2]) for g,r,nf in records.values()))
for s in [(0,0,0),(1,3,3)]:
    pair = ((0,1),(3,4))
    g,r,nf = records[s,pair]
    print("example", s, pair, "rank/flats", r,nf,"gamma",g,"expanded H*",expanded(g,r))
for axis in range(3):
    changes = Counter()
    for s in switches:
        if s[axis] != 0:
            continue
        t = list(s)
        t[axis] = (1,3,3)[axis]
        for pair in braces:
            on, off = records[s,pair][0], records[tuple(t),pair][0]
            changes[tuple(sorted(set((a>b)-(a<b) for a,b in zip(off,on))))] += 1
    print("axis",axis,"signs of off-minus-on coefficients",changes)

def cuts_for(family):
    isol = [certify(g)[2] for g in family]
    d = len(isol[0])
    cuts = []
    for j in range(d-1):
        left = max(h[j][1] for h in isol)
        right = min(h[j+1][0] for h in isol)
        if left >= right:
            return None
        for den in range(1,10001):
            c = sp.Rational(sp.floor(left*den)+1, den)
            if c < right:
                cuts.append(c)
                break
        else:
            cuts.append((left+right)/2)
    return tuple(cuts)

if all(certify(g)[0] == len(g)-1 == certify(g)[1][0]-certify(g)[1][1] for g in gs):
    print("fixed-brace strict cuts:", Counter(cuts_for({records[s,b][0] for s in switches}) for b in braces))
    cuts = cuts_for(gs)
    print("global strict cuts:", cuts)
    if cuts:
        d = len(cuts)+1
        print("global signed integer margins:",
              [min((-1)**(d-j) * sum(a*int(c.p)**i*int(c.q)**(d-i)
                                       for i,a in enumerate(g)) for g in gs)
               for j,c in enumerate(cuts,1)])
        print("all root bands, outward rounded in millionths:",
              [(int(sp.floor(10**6*min(certify(g)[2][j][0] for g in gs))),
                int(sp.ceiling(10**6*max(certify(g)[2][j][1] for g in gs)))) for j in range(d)])
```
