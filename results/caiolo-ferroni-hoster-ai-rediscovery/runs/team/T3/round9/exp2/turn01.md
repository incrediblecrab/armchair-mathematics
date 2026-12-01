```python
from itertools import combinations
from math import perm
import numpy as np
import sympy as sp

t = sp.symbols("t")
terminal_edges = list(combinations(range(4), 2))

def transform(T, sign=1, shift=0):
    return tuple(sorted(tuple(sorted(((sign*u+shift) % 4, (sign*v+shift) % 4)))
                        for u, v in T))

def orbit(T):
    return min(transform(T, shift=j) for j in range(4))

start = ((0, 1), (1, 3))
pairs, seen = [], set()
for T in [start] + [T for s in (2, 3) for T in combinations(terminal_edges, s)]:
    U = transform(T, -1)
    key = tuple(sorted((orbit(T), orbit(U))))
    if key[0] != key[1] and key not in seen:
        seen.add(key)
        pairs.append((T, U))
print("Nontrivial rotation-orbit pairs:", pairs, flush=True)

def compute(T):
    E = [(u, v) for i in range(4) for u, v in
         [(i, 4+i), (4+i, 8+i), (8+i, (i+1)%4), (4+i, 4+(i+1)%4)]] + list(T)
    m, R = len(E), 11
    N = 1 << m
    # From a given flat an outgoing label uniquely specifies its cover.
    # All labels are distinct along a chain, so int64 chain counts are exact.
    assert perm(m, R) < 2**63
    part = np.empty((N, 12), dtype=np.uint8)
    part[0] = np.arange(12)
    rank = np.zeros(N, dtype=np.int8)
    size = np.zeros_like(rank)
    for e, (u, v) in enumerate(E):
        n = 1 << e
        p = part[:n]
        a, b = p[:, u:u+1], p[:, v:v+1]
        part[n:2*n] = np.where(p == b, a, p)
        rank[n:2*n] = rank[:n] + (a[:, 0] != b[:, 0])
        size[n:2*n] = size[:n] + 1
    del part, p, a, b
    assert rank[-1] == R
    hist = np.bincount(rank.astype(np.int32)*(m+1) + size,
                       minlength=(R+1)*(m+1)).reshape(R+1, m+1)
    whitney = hist[:, ::2].sum(axis=1) - hist[:, 1::2].sum(axis=1)
    masks = np.arange(N, dtype=np.int32)
    closure = masks.copy()
    for e in range(m):
        n = 1 << e
        cr, rr = closure.reshape(-1, 2*n), rank.reshape(-1, 2*n)
        cr[:, :n] += n*(rr[:, :n] == rr[:, n:])
    flat = closure == masks
    layers = [masks[flat & (rank == j)] for j in range(R+1)]
    idx = np.full(N, -1, dtype=np.int32)
    for F in layers:
        idx[F] = np.arange(len(F))
    assert len(layers[1]) == m and len(layers[R]) == 1
    width = 1 + (R-1)//2
    D = np.zeros((m, len(layers[1]), width), dtype=np.int64)
    A = np.zeros_like(D)
    for e in range(m):
        D[e, idx[1 << e], 0] = 1
    answer = {}
    for k in range(2, R+1):
        F = layers[k-1]
        missing = (N-1) ^ F
        lastbit = missing & -missing
        gamma = np.zeros(width, dtype=np.int64)
        suffix = D.sum(axis=0) + A.sum(axis=0)
        prefix = np.zeros_like(suffix)
        if k < R:
            DD = np.zeros((m, len(layers[k]), width), dtype=np.int64)
            AA = np.zeros_like(DD)
        for e in range(m):
            bit = 1 << e
            suffix -= D[e] + A[e]
            # In rank-k truncation the only top cover has label min(E \ F).
            gamma += suffix[lastbit == bit].sum(axis=0)
            if k < R:
                H = closure[F | bit]
                diff = H ^ F
                src = np.flatnonzero(((diff & bit) != 0) & ((diff & (bit-1)) == 0))
                dest = idx[H[src]]
                assert np.all(dest >= 0)
                np.add.at(DD[e], dest, suffix[src])
                np.add.at(AA[e, :, 1:], dest, prefix[src, :-1])
                prefix += D[e]
        assert gamma[0] == (-1)**k * whitney[k:].sum()
        w = (k-1)//2 + 1
        assert not gamma[w:].any()
        if k >= 7:
            answer[k] = tuple(map(int, gamma[:w]))
        if k < R:
            D, A = DD, AA
    return answer, hist, tuple(map(len, layers))

def variations(signs):
    s = [v for v in signs if v]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), gens=t, domain=sp.QQ)
    Q = P.exquo(P.gcd(P.diff()))
    seq = Q.sturm()
    left = variations([sp.sign(h.LC())*(-1)**h.degree() for h in seq])
    right = variations([sp.sign(h.eval(0)) for h in seq])
    return (P.degree(), Q.degree(), left, right)

all_g = {k: [] for k in range(7, 12)}
for T, U in pairs:
    base, hist, flats = compute(T)
    twist, hist2, flats2 = compute(U)
    assert np.array_equal(hist, hist2)
    print("PAIR", T, U, "rank-size histograms equal;",
          "flat layer sizes", flats, flats2, flush=True)
    for k in base:
        g, h = base[k], twist[k]
        print(k, "base", g, "reflected-minus-base", tuple(b-a for a,b in zip(g,h)),
              "Sturm(deg,sqfree_deg,V-inf,V0)", sturm(g), sturm(h), flush=True)
        all_g[k].extend((g,h))

# Look for a single rational separator per root gap, common to all twists at a rank.
from fractions import Fraction
grid = sorted({Fraction(-a, 2**b) for a in range(1, 65) for b in range(14)},
              reverse=True)
for k, vectors in all_g.items():
    s, cuts = 1, []
    for z in grid:
        vals = [sum(c*z.numerator**i*z.denominator**(len(g)-1-i)
                    for i,c in enumerate(g)) for g in vectors]
        if all(s*v < 0 for v in vals):
            s = -s
            cuts.append((str(z), min(s*v for v in vals)))
        if len(cuts) == len(vectors[0])-2:
            break
    print("rank", k, "common cuts from zero (point,min signed cleared value):", cuts)
```
