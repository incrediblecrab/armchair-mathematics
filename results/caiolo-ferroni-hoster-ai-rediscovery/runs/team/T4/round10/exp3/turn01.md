```python
from itertools import combinations
from functools import reduce
from operator import xor
from math import comb
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

pairs = list(combinations(range(4), 2))  # 12,13,14,23,24,34, low bit first
N = 1 << 16
E = N - 1
masks = np.arange(N, dtype=np.int32)
x = sp.Symbol("x")

def span(rows):
    a = [0]
    for v in rows:
        a += [w ^ v for w in a]
    return tuple(sorted(a))

def rref(k):
    for piv in combinations(range(6), k):
        free = [(i, j) for i, p in enumerate(piv)
                for j in range(p + 1, 6) if j not in piv]
        for s in range(1 << len(free)):
            b = [1 << p for p in piv]
            for t, (i, j) in enumerate(free):
                if s >> t & 1:
                    b[i] |= 1 << j
            yield tuple(b)

# y_i -> y_i + y_j; a square y_j^2 is affine and drops out.
gens = []
for i in range(4):
    for j in range(4):
        if i == j:
            continue
        images = []
        for a, pair in enumerate(pairs):
            v = 1 << a
            if i in pair and j not in pair:
                other = sum(pair) - i
                v ^= 1 << pairs.index(tuple(sorted((j, other))))
            images.append(v)
        gens.append(tuple(reduce(xor, (images[a] for a in range(6) if q >> a & 1), 0)
                          for q in range(64)))

def orbits(k, expected):
    spaces = {span(b): b for b in rref(k)}
    assert len(spaces) == expected
    unseen = set(spaces)
    out = []
    for U, b in sorted(spaces.items(), key=lambda item: item[1]):
        if U not in unseen:
            continue
        unseen.remove(U)
        todo = [U]
        n = 0
        while todo:
            V = todo.pop()
            n += 1
            for g in gens:
                W = tuple(sorted(g[q] for q in V))
                assert W in spaces
                if W in unseen:
                    unseen.remove(W)
                    todo.append(W)
        out.append((b, n))
    assert not unseen and sum(n for b, n in out) == expected
    return out

linear = [sum(1 << y for y in range(16) if y >> i & 1) for i in range(4)]
monomials = [linear[i] & linear[j] for i, j in pairs]

def flat_layers(b):
    rows = [E, *linear] + [reduce(xor, (v for i, v in enumerate(monomials)
                                        if q >> i & 1), 0) for q in b]
    r = len(rows)
    cols = [sum(1 << a for a, w in enumerate(rows) if w >> y & 1) for y in range(16)]
    ranks = bytearray(N)
    piv = [0] * r
    def visit(start, s, h):
        ranks[s] = h
        for j in range(start, 16):
            v = cols[j]
            while v and piv[v.bit_length()-1]:
                v ^= piv[v.bit_length()-1]
            if v:
                a = v.bit_length()-1
                piv[a] = v
                visit(j+1, s | (1 << j), h+1)
                piv[a] = 0
            else:
                visit(j+1, s | (1 << j), h)
    visit(0, 0, 0)
    rank = np.frombuffer(ranks, dtype=np.uint8).astype(np.int32)
    assert rank[E] == r

    # Independent rank check: count codewords vanishing on each subset.
    zeros = [E ^ w for w in span(rows)]
    assert len(set(zeros)) == 1 << r
    counts = np.bincount(zeros, minlength=N)
    for i in range(16):
        z = counts.reshape(-1, 2, 1 << i)
        z[:, 0, :] += z[:, 1, :]
    assert np.array_equal(counts, 1 << (r - rank))

    flat = np.ones(N, dtype=bool)
    for i in range(16):
        bit = 1 << i
        flat &= ((masks & bit) != 0) | (rank[masks | bit] > rank)
    return [masks[flat & (rank == j)] for j in range(r+1)]

def chow(L):
    r = len(L) - 1
    F = [np.ones((1, 1), dtype=np.int64)]
    flags = [None]
    for i in range(1, r+1):
        fp = np.zeros((len(L[i]), i+1), dtype=np.int64)
        cf = np.ones((len(L[i]), 1 << (i-1)), dtype=np.int64)
        for start in range(0, len(L[i]), 128):
            hi = L[i][start:start+128, None]
            sl = slice(start, start+len(hi))
            for j in range(i):
                A = csr_matrix((hi & L[j]) == L[j], dtype=np.int64)
                terms = int(np.diff(A.indptr).max())
                d = i-j
                bound = terms * int(np.abs(F[j]).max())
                assert int(np.abs(fp[sl]).max()) + (d+1)*bound < 2**63
                v = A @ F[j]
                if d % 2 == 0:
                    v = -v
                for shift in range(d+1):
                    fp[sl, shift:shift+j+1] += v
                if j:
                    assert terms * int(flags[j].max()) < 2**63
                    cf[sl, 1 << (j-1):1 << j] = A @ flags[j]
        F.append(fp)
        flags.append(cf)

    # Propositions 4.6–4.7, with ascending coefficient order.
    h = [0]*(r+1)
    for j in range(r+1):
        for u in range(j+1):
            h[r-j+u] += (-1)**(r-j) * sum(map(int, F[j][:, u]))
    assert h.pop() == 0 and h == h[::-1]

    # Theorem 4.9: independent reconstruction from rank-selected flags.
    beta = list(map(int, flags[r][0]))
    for j in range(r-1):
        for s in range(len(beta)):
            if s >> j & 1:
                beta[s] -= beta[s ^ (1 << j)]
    assert min(beta) >= 0
    gamma = [0]*((r-1)//2+1)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            gamma[s.bit_count()] += beta[(len(beta)-1) ^ s]
    hh = [0]*r
    for j, a in enumerate(gamma):
        for t in range(r-2*j):
            hh[j+t] += a * comb(r-1-2*j, t)
    assert hh == h
    return h, gamma

def sturm(h):
    P = sp.Poly.from_list(h[::-1], gens=x, domain=sp.QQ)
    S = P.exquo(P.gcd(P.diff()))
    chain = S.sturm()
    signs = []
    for loc in (-1, 0, 1):
        vals = [f.eval(0) if loc == 0 else f.LC() * loc**f.degree() for f in chain]
        signs.append([int(sp.sign(v)) for v in vals if v != 0])
    V = tuple(sum(a != b for a, b in zip(row, row[1:])) for row in signs)
    return S.degree(), V, signs

def pf(q):
    return sum(((q >> i) & 1) * ((q >> (5-i)) & 1) for i in range(3)) % 2

def gsign(g, t):
    n, m = t.numerator, t.denominator
    v = sum(a*n**j*m**(len(g)-1-j) for j, a in enumerate(g))
    return (v > 0) - (v < 0)

for k, total in [(2, 651), (3, 1395), (4, 651)]:
    reps = orbits(k, total)
    print("k, orbit count, sizes, sum:", k, len(reps), [n for b,n in reps], total, flush=True)
    gs = []
    for b, n in reps:
        L = flat_layers(b)
        h, g = chow(L)
        deg, V, signs = sturm(h)
        types = sum(pf(q) == 0 for q in span(b) if q)
        hp = [sum(int(s).bit_count() == w for s in L[-2]) for w in (10,12)]
        print("basis, orbit, #rank2 forms, #10/12 coatoms, gamma, degS, V:",
              b, n, types, hp, g, deg, V, flush=True)
        if V[0]-V[2] < deg or V[1]-V[2] > 0:
            print("HIT: ascending H*, Sturm signs:", h, signs, flush=True)
        gs.append(g)
    grid = [Fraction(0)] + [-Fraction(2)**e for e in range(-16, 11)]
    common = [set(gsign(g,t) for g in gs) for t in grid]
    bins = [(str(a),str(b)) for a,b,A,B in zip(grid,grid[1:],common,common[1:])
            if (A,B) in [({1},{-1}),({-1},{1})]]
    print("common sign-changing gamma intervals (near zero endpoint first):", bins, flush=True)
```
