```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random
import numpy as np

# Compute the same coset proportion without a target table:
# Pr_G(fix=k) = Pr_H(fix=k)/k for k>0, by counting (element, fixed coset).
def act(cols, x):
    y = 0
    while x:
        bit = x & -x
        y ^= cols[bit.bit_length()-1]
        x ^= bit
    return y

def compose(a, b):
    return [act(a, x) for x in b]

def span(b):
    t = [0]
    for v in b:
        t += [x ^ v for x in t]
    return t

def kernel(cols):
    piv, null = {}, []
    for i, x in enumerate(cols):
        y = 1 << i
        while x and x.bit_length() in piv:
            a, b = piv[x.bit_length()]
            x, y = x ^ a, y ^ b
        if x:
            piv[x.bit_length()] = (x, y)
        else:
            null.append(y)
    return null

def coordinates(x, basis):
    y = 0
    for i in reversed(range(len(basis))):
        if (x >> (basis[i].bit_length()-1)) & 1:
            y ^= 1 << i
            x ^= basis[i]
    assert x == 0
    return y

def chunks(M):
    return [span(M[i:i+8]) for i in range(0, len(M), 8)]

# The 26-dimensional short-root ideal in the F4 Chevalley Lie algebra mod 2.
# Root coordinates below are doubled. The two Cartan vectors are the
# classes of 2e1 and (1,1,1,1) in the coroot lattice modulo twice itself.
axes = [tuple(s*2*int(i == j) for j in range(4))
        for s in (1, -1) for i in range(4)]
short = axes + list(product((1, -1), repeat=4))
pos = {v: i for i, v in enumerate(short)}
one = [1 << i for i in range(26)]
def root(a):
    M = one.copy()
    neg = tuple(-x for x in a)
    for i, b in enumerate(short):
        if b == neg:
            h = (1 << 24) if a in axes else ((1 << 25) ^ ((a.count(-1) % 2) << 24))
            M[i] ^= h ^ (1 << pos[a])
        else:
            c = tuple(x+y for x, y in zip(a, b))
            if c in pos:
                M[i] ^= 1 << pos[c]
    if a in pos:
        for i, coeff in [(24, a[0]), (25, sum(a)//2)]:
            if coeff % 2:
                M[i] ^= 1 << pos[a]
    assert compose(M, M) == one
    return M

simpleB = [tuple(x-y for x, y in zip(axes[i], axes[i+1])) for i in range(3)] + [axes[3]]
Hgens = [root(tuple(s*x for x in a)) for a in simpleB for s in (1, -1)]
Ggens = Hgens + [root((1, 1, 1, 1))]
base = 1 << 24
assert all(act(M, base) == base for M in Hgens)
pts, seen = [base], {base}
gens = [chunks(M) for M in Ggens]
for x in pts:
    for a, b, c, e in gens:
        y = a[x & 255] ^ b[(x >> 8) & 255] ^ c[(x >> 16) & 255] ^ e[x >> 24]
        if y not in seen:
            pts.append(y)
            seen.add(y)
    assert len(pts) <= 69888
assert len(pts) == 69888
print("F4 orbit:", len(pts), flush=True)
pts = np.array(pts, dtype=np.int32)
chunks_pts = [(pts >> i) & 255 for i in (0, 8, 16, 24)]

# On the eight axial root spaces modulo <base>, B4 acts as Sp8(2).
# Lift every natural-module transvection to the 26-dimensional action.
def pair(x, y):
    return ((((x >> 4) | ((x & 15) << 4)) & y).bit_count() & 1)

nat = [[x & 255 for x in M[:8]] for M in Hgens]
lift = {1 << 3: Hgens[6]}
todo = list(lift)
for v in todo:
    for S, M in zip(nat, Hgens):
        w = act(S, v)
        if w not in lift:
            lift[w] = compose(M, compose(lift[v], M))
            todo.append(w)
assert len(lift) == 255
for v, M in lift.items():
    assert [x & 255 for x in M[:8]] == [x ^ (v if pair(x, v) else 0) for x in one[:8]]

def fixed_points(S):
    M, prev = one.copy(), []
    for k in (0, 4, 1, 5, 2, 6, 3, 7):
        a, b = S[k], 1 << k
        if a != b:
            if pair(a, b):
                steps = [a ^ b]
            else:
                z = next(z for z in range(256) if pair(a, z) and pair(b, z)
                         and all(not pair(a ^ z, p) for p in prev))
                steps = [a ^ z, z ^ b]
            for v in steps:
                S = [x ^ (v if pair(x, v) else 0) for x in S]
                M = compose(M, lift[v])
        prev.append(b)
    assert S == one[:8]
    a, b, c, e = [np.asarray(t, dtype=np.int32)[idx] for t, idx in zip(chunks(M), chunks_pts)]
    f = int(np.count_nonzero((a ^ b ^ c ^ e) == pts))
    assert f > 0
    return f

# Enumerate GL8 rational canonical forms, then weight each invariant
# nonsingular alternating form by 1/|C_GL(A)|. This counts Sp8 classes
# with weight 1/|C_Sp(A)| without needing their names.
def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def pmul(a, b):
    return act([a << i for i in range(b.bit_length())], b)

irreducibles, blocks = [], []
for d in range(1, 9):
    for f in range((1 << d)+1, 2 << d, 2):
        if all(rem(f, g) for g in irreducibles if 2*(g.bit_length()-1) <= d):
            irreducibles.append(f)
            p = 1
            for s in range(1, 8//d+1):
                p = pmul(p, f)
                blocks.append((d*s, f, s, p))

def symbols(n, lo=0):
    if n == 0:
        yield []
    for i in range(lo, len(blocks)):
        b = blocks[i]
        if b[0] <= n:
            for tail in symbols(n-b[0], i):
                yield [b] + tail

def wedge(x, y, pairs):
    return sum(((((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1) << k
               for k, (i, j) in enumerate(pairs))

def on_forms(M, pairs):
    rows = [sum(((v >> i) & 1) << j for j, v in enumerate(M)) for i in range(len(M))]
    return [wedge(rows[i], rows[j], pairs) for i, j in pairs]

rng = Random(2402)
def form_orbits(A, pairs, basis):
    # Any subgroup of the GL centralizer suffices: the fixed count is
    # constant on each of its orbits, and we retain the exact orbit size.
    n, ell = len(A), len(basis)
    if ell == 0:
        yield 0, 1
        return
    comm = kernel([(A[i] << (n*j)) ^ sum(((v >> j) & 1) << (n*k+i)
                                          for k, v in enumerate(A))
                   for j in range(n) for i in range(n)])
    labels = np.arange(1 << ell, dtype=np.int32)
    perms = []
    for _ in range(8):
        while True:
            x = act(comm, rng.getrandbits(len(comm)))
            M = [(x >> (n*j)) & ((1 << n)-1) for j in range(n)]
            if not kernel(M):
                break
        T = on_forms(M, pairs)
        images = [coordinates(act(T, v), basis) for v in basis]
        P = np.empty_like(labels)
        P[0] = 0
        for i, v in enumerate(images):
            P[1 << i:2 << i] = P[:1 << i] ^ v
        perms.append(P)
    while True:
        old = labels
        for P in perms:
            labels = np.minimum(labels, labels[P])
        labels = labels[labels]
        if np.array_equal(old, labels):
            break
    reps, sizes = np.unique(labels, return_counts=True)
    for rep, size in zip(reps, sizes):
        yield act(basis, int(rep)), int(size)

def natural_rep(A, pairs, form, t):
    n = len(A)
    dual = [0]*8
    for i, j in [p for k, p in enumerate(pairs) if (form >> k) & 1] + [
            (n+j, n+j+1) for j in range(0, t, 2)]:
        dual[i] ^= 1 << j
        dual[j] ^= 1 << i
    D = span(dual)
    def B(x, y):
        return (D[x] & y).bit_count() & 1
    rest, us, vs = one[:8], [], []
    while rest:
        u, *rest = rest
        v = next((v for v in rest if B(u, v)), None)
        if v is None:
            return None
        rest = [x ^ (u if B(x, v) else 0) ^ (v if B(x, u) else 0)
                for x in rest if x != v]
        us.append(u)
        vs.append(v)
    P = us + vs
    inv = {x: j for j, x in enumerate(span(P))}
    return [inv[act(A + one[n:8], v)] for v in P]

def sp(t):
    m = t//2
    return (1 << (m*m))*prod((1 << (2*i))-1 for i in range(1, m+1))

hist = Counter()
for sym in symbols(8):
    counts = Counter((f, s) for _, f, s, _ in sym)
    if any(counts[int(bin(f)[2:][::-1], 2), s] != m for (f, s), m in counts.items()):
        continue
    t = counts[3, 1]
    if t % 2:
        continue
    cent = 1
    for f in {b[1] for b in sym}:
        d = f.bit_length()-1
        parts = [s for _, g, s, _ in sym if f == g]
        cent <<= d*sum(sum(s >= i for s in parts)**2 for i in range(1, max(parts)+1))
        for m in Counter(parts).values():
            for j in range(1, m+1):
                q = 1 << (d*j)
                assert cent % q == 0
                cent = cent//q*(q-1)
    A = []
    for dim, f, s, p in sym:
        if (f, s) != (3, 1):
            k = len(A)
            A.extend([1 << (k+j+1) for j in range(dim-1)] + [(p ^ (1 << dim)) << k])
    n = len(A)
    pairs = list(combinations(range(n), 2))
    basis = kernel([v ^ (1 << j) for j, v in enumerate(on_forms(A, pairs))])
    assert len(basis) <= 16
    # The t singleton 1-blocks carry a nonsingular alternating form:
    # rad(B|ker(A-I)) = ker(A-I) intersect im(A-I). Split them off
    # orthogonally. Each invariant cross-pairing gives one extension.
    nullity = len(kernel([v ^ (1 << j) for j, v in enumerate(A)]))
    factor = (prod((1 << t)-(1 << j) for j in range(t))//sp(t)) << (t*nullity)
    for form, size in form_orbits(A, pairs, basis):
        S = natural_rep(A, pairs, form, t)
        if S is not None:
            hist[fixed_points(S)] += Fraction(factor*size, cent)

assert sum(hist.values()) == 1
H = sp(8)
G = 69888*H
counts_H = {k: H*w for k, w in sorted(hist.items())}
assert all(x.denominator == 1 for x in counts_H.values())
assert counts_H[69888] == 1
print("(fixed cosets, number of stabilizer elements):", [(k, int(v)) for k, v in counts_H.items()])
d = 1-sum(w/k for k, w in hist.items())
assert (G*d).denominator == 1
print("derangements:", G*d, "out of", G, "; delta =", d, "; 325*delta-89 =", 325*d-89)
```
