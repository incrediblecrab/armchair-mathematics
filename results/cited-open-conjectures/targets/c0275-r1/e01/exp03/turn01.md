```python
from itertools import combinations, permutations, product
from functools import reduce
from operator import or_
from math import comb, prod
import numpy as np

# Vertex order: 1,2,3,4,a,b. Edge uv (u<v) represents e_u-e_v.
V = range(6)
edges = list(combinations(V, 2))
ends = [(1 << u) | (1 << v) for u, v in edges]
ALL = (1 << 15) - 1

def loc(s):
    if s & 48 == 0:
        return 1
    if s & 48 == 48:
        return -1
    if s & 16:
        return 1 if s & 3 == 3 or s & 12 == 12 else -1
    return -loc(63 ^ s)

assert all(loc(s) == -loc(63 ^ s) for s in range(1, 63))
parts = [(a, b, 63 ^ (a | b)) for a in range(1, 63)
         for b in range(a + 1, 63) if not a & b and b < (63 ^ (a | b))]
assert all(len({loc(a), loc(b), loc(c)}) == 2 for a, b, c in parts)
print("three-block localizations passed:", len(parts),
      "trade signs (a12,a34,a13,a24):", [loc(s) for s in (19, 28, 21, 26)],
      flush=True)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def subsets(s):
    a = s
    while True:
        yield a
        if not a:
            break
        a = (a - 1) & s

def graphic_rank(s):
    components = [1 << i for i in V]
    for e in bits(s):
        u, v = edges[e]
        c = components[u] | components[v]
        for j in bits(c):
            components[j] = c
    return 6 - len(set(components))

rank = [graphic_rank(s) for s in range(ALL + 1)]
exps = {}
for L in range(1, ALL + 1):
    K = ALL ^ L
    if any(rank[L | (1 << e)] == rank[L] for e in bits(K)):
        continue
    if any(rank[L ^ (1 << e)] != rank[L] for e in bits(L)):
        continue
    # K is cyclic flat in M0=N*. Compute beta((N|L)*) and mu+(N/L)
    # by the characteristic-polynomial subset expansion.
    rd = L.bit_count() - rank[L]
    beta = (-1)**(rd - 1) * sum(
        (-1)**x.bit_count() * ((L ^ x).bit_count() - rank[L ^ x])
        for x in subsets(L))
    mu = (-1)**(5 - rank[L]) * sum(
        (-1)**x.bit_count() for x in subsets(K) if rank[L | x] == 5)
    if beta * mu:
        m = L.bit_count()
        exps[m] = exps.get(m, 0) + beta * mu
print("RHS exponents by bracket size:", sorted(exps.items()), flush=True)

trees = []
for T in range(ALL + 1):
    if T.bit_count() != 5 or rank[T] != 5:
        continue
    pos = 0
    for e in bits(T):
        side = 1 << edges[e][0]
        other_edges = [ends[f] for f in bits(T ^ (1 << e))]
        while True:
            old = side
            for uv in other_edges:
                if side & uv:
                    side |= uv
            if old == side:
                break
        # The fundamental cut is positive on e, so the circuit sign on
        # e is opposite its localization when the circuit is + on g.
        if loc(side) < 0:
            pos |= 1 << e
    trees.append((T, pos))

orders, masks, compatible = [], [], []
for p in permutations(V):
    P = sum(1 << e for e, (u, v) in enumerate(edges) if p.index(u) < p.index(v))
    ts = [T for T, pos in trees if P & T == pos]
    if reduce(or_, ts, 0) == ALL:
        orders.append(p)
        masks.append(P)
        compatible.append(ts)

n = len(orders)
print("signed trees, bounded topes:", len(trees), n, flush=True)
assert (len(trees), n) == (1296, 120)

# C[j,P,Q] = coefficient of q^j in the defining face sum.
C = np.zeros((21, n, n), dtype=np.int64)
universe = np.arange(ALL + 1, dtype=np.int32)
pop = np.array([s.bit_count() for s in range(ALL + 1)])
binom = np.array([[(-1)**(j-k) * comb(j,k) if k <= j else 0
                   for k in range(11)] for j in range(11)], dtype=np.int64)
incidences = 0
for i, (P, ts) in enumerate(zip(masks, compatible)):
    cover = np.zeros(ALL + 1, dtype=np.int32)
    cover[ts] = ts
    for e in range(15):
        v = cover.reshape(-1, 2, 1 << e)
        v[:, 1, :] |= v[:, 0, :]
    # cover[U] is the union of all compatible trees contained in U.
    # U is a nonempty face support exactly when this union equals U != 0.
    faces = universe[(cover == universe) & (universe != 0)]
    dims = pop[faces] - 5
    assert dims.min() == 0 and dims.max() == 10
    incidences += len(faces)
    for j, Q in enumerate(masks):
        sep = P ^ Q
        d = sep.bit_count()
        fd = dims[(faces & sep) == 0]
        if not len(fd):
            continue
        assert fd.max() <= 10 - d
        h = np.bincount(fd, minlength=11) @ binom
        C[d:21-d:2, i, j] = (-1)**d * h[:11-d]

assert np.array_equal(C, C.transpose(0, 2, 1))
print("nonempty bounded face incidences, counted per tope:", incidences, flush=True)

def det(A):
    # Fraction-free Bareiss elimination, including pivot signs.
    n = len(A)
    prev, sign = 1, 1
    for k in range(n - 1):
        if not A[k][k]:
            s = next((i for i in range(k + 1, n) if A[i][k]), None)
            if s is None:
                return 0
            A[k], A[s] = A[s], A[k]
            sign = -sign
        row = A[k]
        piv = row[k]
        for i in range(k + 1, n):
            a = A[i]
            w = a[k]
            for j in range(k + 1, n):
                a[j] = (piv * a[j] - w * row[j]) // prev
        prev = piv
    return sign * A[-1][-1]

S2 = np.tensordot(np.array([2**j for j in range(21)]), C, axes=1)
lhs = det(S2.tolist())
rhs = prod(((4**m - 1)//3)**e for m, e in exps.items())
print("q=2: integer equality, LHS mod 101, RHS mod 101, LHS decimal digits:",
      lhs == rhs, lhs % 101, rhs % 101, len(str(abs(lhs))), flush=True)
if lhs != rhs:
    print("exact nonzero difference:", lhs - rhs)
else:
    # Certify the full polynomial for this same object. Reciprocity is
    # checked entrywise, not assumed: q^-10 S_q is polynomial in x=q+q^-1.
    assert np.array_equal(C, C[::-1])
    half = C[10:]
    index = {p: i for i, p in enumerate(orders)}
    actions = {}
    for w, s, t in product(range(2), repeat=3):
        def image(u):
            if u >= 4:
                return u
            u ^= 2*w
            return u ^ (s if u < 2 else t)
        perm = [index[tuple(map(image, p))] for p in orders]
        assert np.array_equal(half[:, perm, :][:, :, perm], half)
        actions[w, s, t] = perm

    # Split by the two commuting within-pair swaps s,t. Equal characters
    # split again by the pair exchange w; the two mixed spaces are isomorphic.
    def block(chars):
        reps = [i for i in range(n) if min(actions[g][i] for g in chars) == i]
        assert len(reps) * len(chars) == n
        B = np.zeros((11, len(reps), len(reps)), dtype=np.int64)
        for g, sg in chars.items():
            cols = [actions[g][i] for i in reps]
            B += sg * half[:, reps, :][:, :, cols]
        return B.astype(object)

    blocks = [(block({g: (-1)**(a*(g[1]+g[2]) + b*g[0]) for g in actions}), 1)
              for a, b in product(range(2), repeat=2)]
    blocks.append((block({g: (-1)**g[1] for g in actions if not g[0]}), 2))
    print("symmetry blocks (dimension, multiplicity):",
          [(B.shape[1], k) for B, k in blocks], flush=True)

    # Both normalized determinants are even polynomials in x of degree
    # <=1200: changing q to -q conjugates S by the tope parity signs.
    # Thus 601 distinct x^2 suffice over Z.
    assert sum((m-1)*e for m, e in exps.items()) == 10*n == 1200
    for x in range(2, 603):
        H = [2, x]
        U = [1, x]
        for k in range(2, 15):
            H.append(x*H[-1] - H[-2])
            U.append(x*U[-1] - U[-2])
        weights = np.array([1] + H[1:11], dtype=object)
        left = 1
        for B, mult in blocks:
            b = B.shape[1]
            A = (weights @ B.reshape(11, -1)).reshape(b, b).tolist()
            left *= det(A)**mult
        right = prod(U[m-1]**e for m, e in exps.items())
        if left != right:
            print("normalized polynomial mismatch at x:", x,
                  "exact difference:", left-right, flush=True)
            break
    else:
        print("FULL POLYNOMIAL IDENTITY certified: 601/601 exact values agree.",
              flush=True)
```
