```python
from collections import defaultdict, Counter
from functools import cache
from itertools import combinations, permutations
from math import comb, prod

import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix

E = list(combinations(range(7), 2))
ei = {e: k for k, e in enumerate(E)}
ALL = (1 << 21) - 1
V = 127

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def subs(s):
    a = s
    while True:
        yield a
        if not a:
            break
        a = (a - 1) & s

graphs = [sum(1 << ei[tuple(sorted(e))] for e in g.edges())
          for g in nx.graph_atlas_g() if len(g) == 7]
ng = len(graphs)
assert ng == 1044
codes = np.array(graphs, dtype=np.int32)
perms = list(permutations(range(7)))
images = np.array([[1 << ei[tuple(sorted((p[i], p[j])))] for p in perms]
                   for i, j in E], dtype=np.int32)
iso = np.full(1 << 21, -1, dtype=np.int16)
auts = {}
for k, n in enumerate(graphs):
    orbit = np.bitwise_or.reduce(images[list(bits(n))], axis=0, initial=0)
    iso[orbit] = k
    auts[n] = np.flatnonzero(orbit == n)
assert iso.min() == 0

cuts = np.array([sum(1 << k for k, (i, j) in enumerate(E)
                     if ((p >> i) ^ (p >> j)) & 1)
                 for p in range(64)], dtype=np.int32)

# Condition on one global vertex-parity vector p, up to simultaneous flip.
# Each block of size b swallowed by the zero set has m^(b-1) phase lifts.
# Its relative parity has probability 2^(1-b) under global p. Swallowed
# blocks across a whole chain are disjoint, so weighting by q^(b-1),
# q=2m, then averaging over p gives exactly the decorated chain count.
conn = np.ones((128, ng), dtype=bool)
for s in range(1, 128):
    first = s & -s
    for u in subs(s ^ first):
        a = u | first
        b = s ^ a
        if b:
            crossing = sum(1 << k for k, (i, j) in enumerate(E)
                           if ((a >> i & 1) and (b >> j & 1)) or
                              ((a >> j & 1) and (b >> i & 1)))
            conn[s] &= (codes & crossing) != 0

@cache
def parts(s):
    if not s:
        return ((),)
    a = s & -s
    return tuple((a | u,) + rest for u in subs(s ^ a)
                 for rest in parts(s ^ a ^ u))

@cache
def shapes(k):
    full = (1 << k) - 1
    return tuple((z, p) for z in range(full + 1) for p in parts(full ^ z))

levels = [[] for _ in range(8)]
addr = {}
for z, p in shapes(7):
    if z.bit_count() != 1:
        row = levels[7 - len(p)]
        addr[z, p] = len(row)
        row.append((z, p))
valid = [np.stack([np.logical_and.reduce(conn[list(p)], axis=0, initial=True)
                   for z, p in row]) for row in levels]

pairs = defaultdict(lambda: ([], []))
for i, row in enumerate(levels):
    for col, (z, p) in enumerate(row):
        unions = [0]
        for b in p:
            unions += [v | b for v in unions]
        for swallowed, groups in shapes(len(p)):
            j = 7 - len(groups)
            zz = z | unions[swallowed]
            if j == i or zz.bit_count() == 1:
                continue
            pp = tuple(unions[g] for g in groups)
            exponent = unions[swallowed].bit_count() - swallowed.bit_count()
            rr, cc = pairs[i, j, exponent]
            rr.append(addr[zz, pp])
            cc.append(col)

steps = defaultdict(list)
for (i, j, e), (rr, cc) in pairs.items():
    A = csr_matrix((np.ones(len(rr), dtype=np.int64), (rr, cc)),
                   shape=(len(levels[j]), len(levels[i])))
    steps[i, j].append((e, A))
del pairs

# tab[G,k,e] = [y^k q^e] of the conditional Gamma contribution.
# Only x^0,...,x^3 are needed. The q-degree is at most 6 because the
# maximal swallowed blocks partition seven vertices. Integer matrix sums
# are safe: Bell(8)'s partition lattice has 1,587,600 maximal chains,
# each with at most 2^8 subchains; the K-factor coefficient norm per
# chain is at most 2^7.
tab = np.empty((ng, 4, 7), dtype=np.int64)
for lo in range(0, ng, 32):
    hi = min(ng, lo + 32)
    width = hi - lo
    bot = np.zeros((1, 1, 4, width), dtype=np.int64)
    bot[0, 0, 0] = 1
    W = [bot]
    for j in range(1, 8):
        nj = len(levels[j])
        w = np.zeros((nj, min(6, j) + 1, 4, width), dtype=np.int64)
        for i in range(j):
            gap = j - i
            u = W[i].copy()
            for h in range(1, min(3, gap) + 1):
                u[:, :, h:] += W[i][:, :, :4-h]
            if gap % 2 == 0:
                u *= -1
            for e, A in steps[i, j]:
                d = min(u.shape[1], w.shape[1] - e)
                v = A @ u[:, :d].reshape(len(levels[i]), -1)
                w[:, e:e+d] += v.reshape(nj, d, 4, width)
        w *= valid[j][:, None, None, lo:hi]
        W.append(w)
    H = np.zeros((7, 4, width), dtype=np.int64)
    for i in range(4, 8):
        h = 7 - i
        for e in range(7):
            ids = [a for a, (z, p) in enumerate(levels[i])
                   if i - z.bit_count() == e]
            if ids:
                v = W[i][ids, :7-e, :4-h].sum(axis=0)
                H[e:e+len(v), h:] += (-1)**h * v
    for k in range(1, 4):
        for j in range(k):
            H[:, k] -= comb(6-2*j, k-j) * H[:, j]
    tab[lo:hi] = H.transpose(2, 1, 0)

# Shift to t=m-2, so q=4+2t. Pack polynomials at a power of two large
# enough to recover every signed discriminant coefficient without carries.
shift = np.array([[comb(i, j)*4**(i-j)*2**j if j <= i else 0
                   for j in range(7)] for i in range(7)], dtype=np.int64)
assert int(np.abs(tab).max()) * int(shift.sum(axis=0).max()) < 2**63
tab = tab @ shift
C = int(np.abs(tab).max())
nb = (108 * (7*C)**4 + 2).bit_length()
B = 1 << nb

def pack(row):
    return sum(int(a) << (nb*i) for i, a in enumerate(row))

def unpack(v):
    c = []
    while v:
        a = v & (B-1)
        if a >= B//2:
            a -= B
        c.append(a)
        v = (v-a) >> nb
    return c or [0]

packed = np.array([[pack(row) for row in g] for g in tab], dtype=object)

def sign_reps(n):
    # n is the single-parity edge set. Gauge its spanning forest even.
    comp = list(range(7))
    forest = 0
    for k in bits(n):
        i, j = E[k]
        a, b = comp[i], comp[j]
        if a != b:
            forest |= 1 << k
            comp = [a if c == b else c for c in comp]
    chords = list(bits(n ^ forest))
    masks = [0]
    for k in chords:
        masks += [s | (1 << k) for s in masks]
    aut = auts[n]
    if len(aut) == 1 or not chords:
        return np.array(masks, dtype=np.int32)
    fix = {int(c) & forest: int(c) & n for c in cuts}
    index = {s: i for i, s in enumerate(masks)}
    action = np.array([[index[int(b) ^ fix[int(b) & forest]]
                        for b in images[k, aut]] for k in chords],
                      dtype=np.int32)
    seen = np.zeros(len(masks), dtype=bool)
    reps = []
    for s, mask in enumerate(masks):
        if not seen[s]:
            reps.append(mask)
            orb = np.bitwise_xor.reduce(action[list(bits(s))], axis=0, initial=0)
            seen[orb] = True
    assert seen.all()
    return np.array(reps, dtype=np.int32)

def edges(mask):
    return [E[k] for k in bits(mask)]

counts = Counter()
distinct = set()
degrees = Counter()
minimum = None
least_shifted = None
weak_gamma = 0
sturm_needed = 0
print("conditional graph tables complete", flush=True)
for doubled in range(22):
    for n in graphs:
        if n.bit_count() != 21-doubled:
            continue
        signs = sign_reps(n)
        counts[doubled] += len(signs)
        for start in range(0, len(signs), 128):
            ss = signs[start:start+128]
            ids = iso[ALL ^ ss[:, None] ^ (cuts & n)[None, :]]
            sums = packed[ids].sum(axis=1)
            for s, row in zip(ss, sums):
                assert all(a % 64 == 0 for a in row)
                g = tuple(a // 64 for a in row)
                if g in distinct:
                    continue
                distinct.add(g)
                gc = [unpack(v) for v in g]
                at2 = tuple(v[0] for v in gc)
                if n in (0, ALL) and s == 0:
                    order = 2 if n == ALL else 4
                    assert at2[0] == 6*(order-1)*prod(1+i*order for i in range(6))
                    print("uniform-parity check:", doubled, at2, flush=True)
                weak_gamma += int(any(a[0] <= 0 or min(a) < 0 for a in gc))
                a, b, c, d = g
                D = unpack(b*b*c*c - 4*a*c**3 - 4*b**3*d
                           - 27*a*a*d*d + 18*a*b*c*d)
                degrees[len(D)-1] += 1
                least_shifted = min(D) if least_shifted is None else min(least_shifted, *D)
                if minimum is None or D[0] < minimum[0]:
                    minimum = (D[0], edges(ALL ^ n), edges(int(s)), at2)
                if min(D) < 0 or D[0] <= 0:
                    import sympy as sp
                    sturm_needed += 1
                    t = sp.Symbol("t")
                    P = sp.Poly.from_list(D[::-1], gens=t)
                    intervals = P.intervals(eps=sp.Rational(1, 4)) if not P.is_zero else []
                    probes = {0}
                    for ((l, r), mult) in intervals:
                        probes.update(range(max(0, int(sp.floor(l))-1),
                                            max(0, int(sp.ceiling(r))+2)))
                    for u in sorted(probes):
                        if P.eval(u) < 0:
                            gu = tuple(sum(v*u**j for j, v in enumerate(h)) for h in gc)
                            print("HIT: doubled, odd singles, m, Gamma ascending, discriminant:",
                                  edges(ALL ^ n), edges(int(s)), 2+u, gu, P.eval(u),
                                  flush=True)
                            raise SystemExit
    if doubled == 0:
        assert counts[0] == 54
    print("double edges, orbits, cumulative distinct cubics:",
          doubled, counts[doubled], len(distinct), flush=True)

print("total orbits:", sum(counts.values()), "distinct:", len(distinct))
print("discriminant degree histogram:", sorted(degrees.items()))
print("least shifted discriminant coefficient:", least_shifted,
      "polynomials requiring real-root isolation:", sturm_needed)
print("cubics not strictly positive at t=0 and coefficientwise nonnegative in t:", weak_gamma)
print("minimum discriminant at m=2; doubled edges, odd singles, Gamma:", minimum)
```
