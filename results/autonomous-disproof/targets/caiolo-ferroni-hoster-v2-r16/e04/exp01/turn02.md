```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb
import numpy as np
from scipy import sparse
import sympy as sp

axes, pairs = (1, 2, 4), (3, 5, 6)

# Triple-subspace normal form for the three projection kernels K_i in S:
# T[m] lines belonging to precisely the kernels in mask m, 0 <= m <= 6;
# T[7] planes with three distinct kernel lines. The triple intersection is zero.
def dim(T):
    return sum(T) + T[7]

def kd(T, i):
    return T[i] + T[7] + sum(T[p] for p in pairs if p & i)

def top(abc):
    T = [0]*8
    for i, n in zip(axes, abc):
        T[7 ^ i] = n
    return tuple(T)

def hyperplanes(T):
    # Enumerate binary functionals, batching identical zero/nonzero patterns.
    choices = [((), 1)]
    for m in range(7):
        if T[m]:
            choices += [(J+(m,), w*((1 << T[m])-1)) for J, w in choices]
    h = T[7]
    n = (1 << h)-1
    # On the h plane copies a functional is a pair (A,B).
    # Its image on the relation space is {(Av,Bv,(A+B)v)}.
    mixed = [(0, 0, 1)]
    if n:
        mixed += [(p, 1 << p, n) for p in pairs]
    if n > 1:
        mixed.append((7, (1 << 3) | (1 << 5), n*(n-1)))
    row = Counter()
    K = {i: kd(T, i) for i in axes}
    for J, w in choices:
        active = 0
        for m in J:
            active |= m
        pair_rel = sum(1 << p for p in pairs if p in J)
        for e, rel, mult in mixed:
            if not J and not e:
                continue
            e |= active
            # Ranks of the evaluations on K_i and on relations in sum_i K_i.
            rr = min(2, (rel | pair_rel).bit_count())
            U = [0]*8
            U[0] = T[0]-1 + e.bit_count()-rr
            U[7] = h + pair_rel.bit_count()-rr
            for p in pairs:
                U[p] = T[p] - int(p in J)
            for i in axes:
                U[i] = K[i] - int(bool(e & i)) - U[7] - sum(U[p] for p in pairs if p & i)
            U = tuple(U)
            assert min(U) >= 0 and dim(U) == dim(T)-1
            row[U] += w*mult
    assert sum(row.values()) == (1 << dim(T))-1
    return row

def points(T, m):
    # Number of retained points in S; a point in exactly one kernel uses two blocks.
    pure = {p: (1 << T[p])-1 for p in pairs}
    return (sum((1 << kd(T, i))-1 for i in axes) - 2*sum(pure.values())
            + sum(pure[7 ^ i] for i in axes if i & m))

dims = [d for d in combinations_with_replacement(range(2, 6), 3) if sum(d) <= 12]
targets = {top(d): d for d in dims}
R = max(map(sum, dims))
levels = [set() for _ in range(R+1)]
for T in targets:
    levels[dim(T)].add(T)
down = {}
for r in range(R, 0, -1):
    for T in levels[r]:
        down[T] = hyperplanes(T)
        levels[r-1].update(down[T])
levels = [sorted(L) for L in levels]
loc = [{T: i for i, T in enumerate(L)} for L in levels]
print("ambient types by rank:", list(map(len, levels)), flush=True)

pt = {T: tuple(points(T, m) for m in range(8)) for L in levels for T in L}
admit = {T: tuple(all(pt[Y][m] < pt[T][m] for Y in down.get(T, ())) for m in range(8))
         for L in levels for T in L}

@cache
def gaussian(r, k):
    if k < 0 or k > r:
        return 0
    if k == 0:
        return 1
    return gaussian(r-1, k-1) + (1 << k)*gaussian(r-1, k)

def sturm(H):
    x = sp.Symbol("x")
    sf = sp.Poly.from_list(list(reversed(H)), x, domain=sp.ZZ).sqf_part()
    chain = [sf, sf.diff().primitive()[1]]
    while chain[-1].degree() > 0:
        a, b = chain[-2:]
        # Positive-leading divisor: pseudo-remainder has the Euclidean remainder's sign.
        c = -a.prem(b if b.LC() > 0 else -b)
        assert not c.is_zero
        chain.append(c.primitive()[1])
    def V(values):
        signs = [int(v) > 0 for v in values if v != 0]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    return (sf.degree(), V([f.LC()*(-1)**f.degree() for f in chain]),
            V([f.eval(0) for f in chain]), V([f.LC() for f in chain]))

# Exact coefficient packing. Every chain in the bottom inverse followed by A
# sits in a complete ambient flag and is specified there by a subset of ranks.
# Each chain product has coefficient 1-norm <= 2^R. Hence each H coefficient
# has magnitude < 2^(R(R+1)/2+2R), well below half the radix.
radix = 1 << 128
assert R*(R+1)//2 + 2*R < 127
A = [(-radix)**d for d in range(R+1)]
C = [(-1)**d * ((radix**(d+1)-1)//(radix-1)) for d in range(R+1)]

def unpack(v, length):
    out = []
    for _ in range(length):
        z = v % radix
        if z >= radix//2:
            z -= radix
        out.append(z)
        v = (v-z)//radix
    assert v == 0
    return tuple(out)

def gamma(H):
    deg = len(H)-1
    g = []
    for i in range(deg//2+1):
        g.append(H[i]-sum(z*comb(deg-2*j, i-j) for j,z in enumerate(g)))
    return tuple(g)

F = [[[1] for _ in range(8)]]   # F[k][mask][type] = bottom row of C^{-1}
prev = [sparse.eye(1, format="csr", dtype=np.int64)]
result = {}
for r in range(1, R+1):
    L = levels[r]
    I, J, W = [], [], []
    for i, T in enumerate(L):
        for Y, w in down[T].items():
            I.append(i); J.append(loc[r-1][Y]); W.append(w)
    D = sparse.csr_matrix((W, (I,J)), shape=(len(L),len(levels[r-1])), dtype=np.int64)
    N = []
    for k in range(r):
        div = (1 << (r-k))-1
        assert gaussian(r,k)*div < 2**63
        M = (D @ prev[k]).tocsr()
        assert np.all(M.data % div == 0)
        M.data //= div
        assert np.all(np.asarray(M.sum(axis=1)).ravel() == gaussian(r,k))
        N.append(M)
    # N now counts ALL contained subspaces with no flat tests on intermediate ranks.
    Fr = [[0]*len(L) for _ in range(8)]
    for i, T in enumerate(L):
        masks = [m for m in range(8) if admit[T][m]]
        if not masks:
            continue
        target = T in targets
        if target:
            assert len(masks) == 8
            extra = [0]*8
            counts = [[0]*r+[1] for _ in range(8)]
        for k, M in enumerate(N):
            a,b = M.indptr[i:i+2]
            row = list(zip(M.indices[a:b].tolist(), M.data[a:b].tolist()))
            for m in masks:
                f = F[k][m]
                s = sum(w*f[j] for j,w in row)
                Fr[m][i] -= C[r-k]*s
                if target:
                    extra[m] += A[r-k]*s
                    counts[m][k] = sum(w for j,w in row if admit[levels[k][j]][m])
        if target:
            for m in masks:
                H = unpack(Fr[m][i]+extra[m], r)
                assert H == H[::-1] and H[0] > 0 and min(H) >= 0
                G = gamma(H)
                cert = sturm(H)
                result[targets[T],m] = (H,G,cert,tuple(counts[m]))
                if cert[1]-cert[3] < cert[0] or cert[2] != cert[3]:
                    print("CANDIDATE q=2", targets[T], "restore", m, "H", H, "Sturm", cert, flush=True)
    F.append(Fr)
    prev = N + [sparse.eye(len(L), format="csr", dtype=np.int64)]

seed_H = [(3584,58964,199868), (4864,74908,249100), (6144,90168,294984), (7424,105068,338816)]
seed_ranks = [(1,27,261,990,606,63,1), (1,30,307,1044,612,63,1),
              (1,33,344,1071,618,63,1), (1,36,372,1098,624,63,1)]
for m in range(8):
    H,G,cert,counts = result[(2,2,2),m]
    assert H[:3] == seed_H[m.bit_count()] and counts == seed_ranks[m.bit_count()]
assert len(result) == len(dims)*8
print("seed agrees with direct enumeration for every mask")
for abc in dims:
    H,G,cert,counts = result[abc,0]
    print(abc, "unrestored gamma", G, "Sturm outcomes over all 8 masks",
          dict(Counter(result[abc,m][2] for m in range(8))))
print("total", len(result), "distinct H polynomials", len({v[0] for v in result.values()}))
print("rank-12 asymmetric example (3,4,5), no restore:", result[(3,4,5),0])
```
