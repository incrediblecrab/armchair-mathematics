```python
from itertools import combinations, product
from math import perm
from fractions import Fraction
import numpy as np
import sympy as sp

# Vertices 5 and 6 denote infinity and z, respectively.
edges = list(combinations(range(7), 2))
core = sorted({tuple(sorted(f)) for i in range(5) for f in
               [(5, i, (i+1) % 5), (i, (i+1) % 5, (i+3) % 5)]})
base = core + [(a, b, 6) for a, b in combinations((0, 1, 3, 5), 2)]
missing = sorted(set(combinations(range(6), 3)) - set(core))
assert (len(core), len(base), len(missing)) == (10, 16, 10)

def boundary(faces):
    M = np.zeros((len(edges), len(faces)), dtype=np.int64)
    for j, (a, b, c) in enumerate(faces):
        for edge, sign in [((b, c), 1), ((a, c), -1), ((a, b), 1)]:
            M[edges.index(edge), j] = sign
    return M

def kernel(M, p):
    A = M.copy() % p
    piv = []
    for j in range(A.shape[1]):
        k = len(piv)
        nz = np.flatnonzero(A[k:, j])
        if not len(nz):
            continue
        i = k + nz[0]
        A[[k, i]] = A[[i, k]]
        row = A[k] * pow(int(A[k, j]), -1, p) % p
        A = (A - A[:, j, None] * row) % p
        A[k] = row
        piv.append(j)
    free = sorted(set(range(A.shape[1])) - set(piv))
    K = np.zeros((len(free), A.shape[1]), dtype=np.int64)
    for i, j in enumerate(free):
        K[i, j] = 1
        K[i, piv] = -A[:len(piv), j] % p
    assert not np.any((M @ K.T) % p)
    return len(piv), K

core_ranks = [kernel(boundary(core), p)[0] for p in (2, 3)]
print("core ranks (F2,F3):", core_ranks, flush=True)
assert core_ranks == [9, 10]

def lattice(M, p):
    n = M.shape[1]
    fullrank, K = kernel(M, p)
    assert fullrank == 13
    masks = np.arange(1 << n, dtype=np.int32)
    sizes = np.fromiter((s.bit_count() for s in range(1 << n)), np.int8)
    counts = np.zeros(len(masks), dtype=np.int32)
    for a in product(range(p), repeat=len(K)):
        v = (np.array(a, dtype=np.int64) @ K) % p
        counts[sum(1 << int(i) for i in np.flatnonzero(v))] += 1
    # Subset zeta transform: counts[S] = |ker(boundary restricted to S)|.
    for j in range(n):
        t = counts.reshape(-1, 2, 1 << j)
        t[:, 1] += t[:, 0]
    nullity = np.full(p**len(K) + 1, -1, dtype=np.int8)
    for i in range(len(K)+1):
        nullity[p**i] = i
    assert np.all(nullity[counts] >= 0)
    rank = sizes - nullity[counts]
    cl = masks.copy()
    for j in range(n):
        b = 1 << j
        cl[rank[masks | b] == rank] |= b
    assert np.array_equal(cl[cl], cl) and np.array_equal(rank[cl], rank)
    flats = [masks[(cl == masks) & (rank == k)] for k in range(fullrank+1)]
    # Whitney subset expansion checks the number of fully descending chains.
    spanning_sizes = sizes[rank == fullrank]
    abs_mu = (-1)**fullrank * int(np.where(spanning_sizes % 2, -1, 1).sum())
    return cl, flats, abs_mu

def gamma(M, p):
    n = M.shape[1]
    cl, flats, abs_mu = lattice(M, p)
    r = len(flats)-1
    # A label sequence determines its chain, so all counts fit in int64.
    assert perm(n, r) < 2**63
    ix = np.empty(len(cl), dtype=np.int32)
    for layer in flats:
        ix[layer] = np.arange(len(layer))
    # D means previous comparison was not an ascent; A means it was.
    # Sentinel last label n lets the first cover contribute no ascent.
    D = np.zeros((1, n+1, 1), dtype=np.int64)
    A = np.zeros_like(D)
    D[0, n, 0] = 1
    for k in range(r):
        F, U = flats[k:k+2]
        w, w2 = D.shape[2], (k+1)//2 + 1
        ND = np.zeros((len(U), n+1, w2), dtype=np.int64)
        NA = np.zeros_like(ND)
        greater = D.sum(axis=1) + A.sum(axis=1)
        less_D = np.zeros_like(greater)
        for j in range(n):
            greater -= D[:, j] + A[:, j]
            b = 1 << j
            T = cl[F | b]
            # j is the least element of T \ F: emit each cover exactly once.
            src = np.flatnonzero(((T ^ F) & (2*b-1)) == b)
            dst = ix[T[src]]
            np.add.at(ND[:, j, :w], dst, greater[src])
            if k+1 < r and w2 > 1:
                np.add.at(NA[:, j, 1:], dst, less_D[src, :w2-1])
            less_D += D[:, j]
        D, A = ND, NA
    g = tuple(map(int, D[0].sum(axis=0)))
    assert g[0] == abs_mu and not A.any()
    return g, sum(map(len, flats))

t = sp.symbols("t")
def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    S = P.sqf_part()
    chain = S.sturm()
    def variations(vals):
        signs = [sp.sign(v) for v in vals if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    vm = variations([f.LC()*(-1)**f.degree() for f in chain])
    vz = variations([f.eval(0) for f in chain])
    vp = variations([f.LC() for f in chain])
    return P.degree(), S.degree(), vm, vz, vp

groups = {}
for f in [None] + missing:
    M = boundary(base if f is None else base + [f])
    for p in (2, 3):
        g, nf = gamma(M, p)
        groups.setdefault(g, []).append((p, f, nf))
        print("case", p, f, "flats", nf, "g0", g[0], flush=True)

for g, cases in groups.items():
    print("cases", [(p, f) for p, f, _ in cases], "gamma", g,
          "(deg,sqfdeg,V-inf,V0,V+inf)", sturm(g), flush=True)

def evalsign(g, q):
    a, b = q.numerator, q.denominator
    v = sum(c*a**i*b**(len(g)-1-i) for i,c in enumerate(g))
    return (v > 0) - (v < 0)

if all(len(g) == 7 and g[0] > 0 and g[-1] > 0 for g in groups):
    for mesh in (1, 4, 16, 64):
        found = []
        for e in range(-32, 12):
            for j in range(mesh):
                q = -Fraction(2)**e * Fraction(mesh+j, mesh)
                if all(evalsign(g, q) == (-1)**(1+len(found)) for g in groups):
                    found.append(q)
                    if len(found) == 5:
                        break
            if len(found) == 5:
                break
        if len(found) == 5:
            print("common separators from 0 toward -infinity:", *found)
            break
```
