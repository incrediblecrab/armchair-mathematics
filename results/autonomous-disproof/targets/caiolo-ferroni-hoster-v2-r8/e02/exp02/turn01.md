```python
from itertools import combinations, permutations, product
from collections import Counter
from math import comb, perm
import numpy as np
import sympy as sp

V = tuple(range(6))  # 5 denotes infinity
edges = list(combinations(V, 2))
P = {tuple(sorted(t)) for i in range(5)
     for t in [(5, i, (i+1) % 5), (i, (i+1) % 5, (i+3) % 5)]}
missing = sorted(set(combinations(V, 3)) - P)
base = sorted(P)
pop = np.array([s.bit_count() for s in range(1 << 15)], dtype=np.int64)
z = sp.Symbol("z")

def subset_ranks(triangles, p):
    n = len(triangles)
    M = np.zeros((15, n), dtype=np.int64)
    for j, (a, b, c) in enumerate(triangles):
        for e, v in [((b, c), 1), ((a, c), -1), ((a, b), 1)]:
            M[edges.index(e), j] = v % p
    original = M.copy()
    piv = []
    for j in range(n):
        k = len(piv)
        candidates = np.flatnonzero(M[k:, j])
        if not len(candidates):
            continue
        i = k + candidates[0]
        M[[k, i]] = M[[i, k]]
        M[k] = (M[k] * pow(int(M[k, j]), -1, p)) % p
        factors = M[:, j].copy()
        factors[k] = 0
        M = (M - factors[:, None] * M[k]) % p
        piv.append(j)
    free = sorted(set(range(n)) - set(piv))
    T = np.array(list(product(range(p), repeat=len(free))), dtype=np.int64)
    relations = np.zeros((len(T), n), dtype=np.int64)
    relations[:, free] = T
    relations[:, piv] = (-T @ M[:len(piv), free].T) % p
    assert not np.any((relations @ original.T) % p)
    support = (relations != 0) @ (1 << np.arange(n, dtype=np.int64))
    counts = np.bincount(support, minlength=1 << n)
    for j in range(n):
        a = counts.reshape(-1, 2, 1 << j)
        a[:, 1] += a[:, 0]
    # The kernel vectors supported inside S number p^(|S|-rank(S)).
    nullity = np.full(len(T)+1, -1, dtype=np.int64)
    for i in range(len(free)+1):
        nullity[p**i] = i
    assert np.all(nullity[counts] >= 0)
    return pop[:1 << n] - nullity[counts]

control = tuple(int(subset_ranks(base, p)[-1]) for p in (2, 3))
print("P ranks (F2,F3):", control, flush=True)
assert control == (9, 10)

actions = []
for pi in permutations(V):
    def image(t):
        return tuple(sorted(pi[v] for v in t))
    if {image(t) for t in P} == P:
        actions.append(tuple(missing.index(image(t)) for t in missing))
print("stabilizer:", len(actions), "missing triangle indices 0..9:", missing)
reps = []
for k in (3, 4, 5):
    seen = set()
    for s in combinations(range(10), k):
        if s not in seen:
            orbit = {tuple(sorted(a[i] for i in s)) for a in actions}
            assert not seen.intersection(orbit)
            seen.update(orbit)
            reps.append((s, len(orbit)))
    assert len(seen) == comb(10, k)
    print("addition size", k, "orbit sizes", [m for s, m in reps if len(s) == k])

def lattice(ranks, n):
    masks = np.arange(1 << n, dtype=np.int64)
    closure = masks.copy()
    for j in range(n):
        b = 1 << j
        R = ranks.reshape(-1, 2, b)
        closure.reshape(-1, 2, b)[:, 0] |= b * (R[:, 0] == R[:, 1])
    flat = closure == masks
    assert np.array_equal(closure[closure], closure)
    assert np.array_equal(ranks[closure], ranks)
    return closure, [masks[flat & (ranks == k)] for k in range(int(ranks[-1])+1)]

def chain_gamma(cl, levels, n):
    r = len(levels)-1
    w = (r-1)//2 + 1
    index = np.full(len(cl), -1, dtype=np.int64)
    for level in levels:
        index[level] = np.arange(len(level))
    D = np.zeros((len(levels[1]), n, w), dtype=np.int64)
    A = np.zeros_like(D)
    for j, f in enumerate(map(int, levels[1])):
        D[j, (f & -f).bit_length()-1, 0] = 1
    for k in range(1, r):
        F = levels[k]
        desc_suffix = np.cumsum((D+A)[:, ::-1, :], axis=1)[:, ::-1, :]
        asc_prefix = np.cumsum(D, axis=1)
        nextD = np.zeros((len(levels[k+1]), n, w), dtype=np.int64)
        nextA = np.zeros_like(nextD)
        for i in range(n):
            b = 1 << i
            G = cl[F | b]
            take = ((G ^ F) & (2*b-1)) == b  # min(G\F) = i
            dest = index[G[take]]
            assert np.array_equal(levels[k+1][dest], G[take])
            if i+1 < n:
                np.add.at(nextD[:, i, :], dest, desc_suffix[take, i+1, :])
            if i and k+1 < r:
                np.add.at(nextA[:, i, 1:], dest, asc_prefix[take, i-1, :-1])
        D, A = nextD, nextA
    return tuple(map(int, D.sum(axis=(0, 1))))

def convolution_H(levels, n):
    # Solve (QH*)_(F,top)=C_(F,top), retaining every coefficient.
    r = len(levels)-1
    N = 1 << n
    # Cover labels determine each chain from its start. Thus at most
    # perm(n,r)*2^(r-1) bounds any H coefficient; this also bounds the
    # signed convolution accumulators after multiplying by N*(r+1).
    assert N*(r+1)*perm(n, r)*2**(r-1)+1 < 2**63
    H = []
    for i, F in enumerate(levels):
        v = np.zeros((len(F), r-i+1), dtype=np.int64)
        v[:, r-i] = (-1)**(r-i)
        H.append(v)
    for j in range(r, 0, -1):
        w = max(1, r-j)
        assert not H[j][:, w:].any()
        Z = np.zeros((N, w), dtype=np.int64)
        Z[levels[j]] = H[j][:, :w]
        for t in range(n):
            v = Z.reshape(-1, 2, 1 << t, w)
            v[:, 0] += v[:, 1]
        for i in range(j):
            d = j-i
            vals = (-1)**(d+1) * Z[levels[i]]
            for shift in range(d+1):
                H[i][:, shift:shift+w] += vals
    assert H[0][0, -1] == 0
    return tuple(map(int, H[0][0, :-1]))

def sturm(g):
    f = sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ)
    s = f.sqf_part()
    seq = s.sturm()
    def variations(values):
        signs = [sp.sign(v) for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (s.degree(), variations([a.LC()*(-1)**a.degree() for a in seq]),
            variations([a.eval(0) for a in seq]))

all_g = []
stats = Counter()
deltas = Counter()
for s, mult in reps:
    triangles = base + [missing[i] for i in s]
    n = len(triangles)
    paired = []
    ranks2 = None
    for p in (2, 3):
        ranks = subset_ranks(triangles, p)
        r = int(ranks[-1])
        cl, levels = lattice(ranks, n)
        g = chain_gamma(cl, levels, n)
        H = convolution_H(levels, n)
        expanded = tuple(sum(c*comb(r-1-2*k, j-k)
                             for k, c in enumerate(g) if 0 <= j-k <= r-1-2*k)
                         for j in range(r))
        assert H == expanded, (s, p, H, expanded)
        sd, left, right = sturm(g)
        stats[len(s), p, r, sd, left, right] += 1
        if left-right != sd or H[0] == 0:
            print("INSPECT:", triangles, "field", p, "H", H, "gamma", g,
                  "squarefree degree and variations", (sd, left, right), flush=True)
        paired.append(g)
        all_g.append(g)
        if p == 2:
            ranks2 = ranks
    delta = tuple(b-a for a, b in zip(*paired))
    changed = np.flatnonzero(ranks != ranks2)
    deltas[len(changed), delta] += 1
    print("rep", s, "multiplicity", mult, "gamma2", paired[0], "gamma3", paired[1],
          "changed subset sizes", dict(Counter(map(int, pop[changed]))), flush=True)

print("counts (additions,field,rank,squarefree degree,V(-inf),V(0)):", dict(stats))
print("counts (number of changed subset ranks,gamma3-gamma2):", dict(deltas))
if all(len(g) == 5 and min(g) > 0 for g in all_g):
    # Seek short common rational isolators in addition to the individual Sturm tests.
    cuts = sorted({sp.Rational(a, 2**b) for a in range(1, 65) for b in range(17)})
    def value(g, t):  # denominator-cleared Gamma(-t)
        a, b = map(int, t.as_numer_denom())
        return sum(c*(-a)**i*b**(4-i) for i, c in enumerate(g))
    previous = 0
    for sign in (-1, 1, -1):
        valid = [t for t in cuts if t > previous and all(sign*value(g, t) > 0 for g in all_g)]
        if not valid:
            break
        t = min(valid, key=lambda x: (int(x.p)+int(x.q), x))
        vals = [value(g, t) for g in all_g]
        print("common cut z =", -t, "range of denominator-cleared values:", min(vals), max(vals))
        previous = t
```
