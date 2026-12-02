```python
from itertools import combinations, permutations
from math import comb, perm
from fractions import Fraction
import numpy as np
import sympy as sp

def orbit(c):
    out = set()
    for p in permutations(range(3)):
        for q in permutations(range(3)):
            pairs = [(p[i // 3], q[i % 3]) for i in c]
            out.add(tuple(sorted(3*a+b for a,b in pairs)))
            out.add(tuple(sorted(3*b+a for a,b in pairs)))
    return out

cases = {}
for k in (3, 4):
    seen = set()
    for c in combinations(range(9), k):
        if c not in seen:
            o = orbit(c)
            assert not seen.intersection(o)
            cases[c] = len(o)
            seen.update(o)
    assert len(seen) == comb(9, k)

def lattice(edges):
    n = len(edges)
    N = 1 << n
    ids = np.arange(N, dtype=np.int32)
    pop = np.fromiter((i.bit_count() for i in range(N)), np.int8, count=N)
    ind = np.ones(N, dtype=bool)
    for X in range(128):
        k = X.bit_count()
        if k < 2:
            continue
        mask = sum(1 << i for i,(a,b) in enumerate(edges)
                   if X & (1 << a) and X & (1 << b))
        if mask.bit_count() > 2*k-3:
            ind &= pop[ids & mask] <= 2*k-3
    assert ind[pop < 6].all()
    circuits6 = int(np.count_nonzero((pop == 6) & ~ind))
    rank = np.where(ind, pop, np.int8(0))
    bits = [1 << i for i in range(n)]
    for b in bits:
        t = rank.reshape(-1, 2, b)
        np.maximum(t[:, 1], t[:, 0], out=t[:, 1])
    r = int(rank[-1])
    assert r == 11
    cl = np.zeros_like(ids)
    for b in bits:
        cl |= (rank[ids | b] == rank).astype(np.int32) * b
    flats = ids[cl == ids]
    levels = [flats[rank[flats] == j] for j in range(r+1)]
    mu = int(np.sum(1 - 2*(pop[rank == r] % 2), dtype=np.int64))
    return bits, cl.tolist(), levels, circuits6, mu

def labelled_gamma(bits, cl, r):
    n = len(bits)
    # A label sequence determines its chain, so each packed digit is < 2**shift.
    shift = perm(n, r).bit_length() + 1
    state = {0: ([0]*n, [0]*n)}
    for k in range(r):
        nxt = {}
        for f,(D,A) in state.items():
            higher = sum(D) + sum(A) + int(k == 0)
            lower_D = 0
            for e,b in enumerate(bits):
                higher -= D[e] + A[e]
                if not (f & b) and (higher or lower_D):
                    g = cl[f | b]
                    if ((g ^ f) & (b-1)) == 0:
                        if g not in nxt:
                            nxt[g] = ([0]*n, [0]*n)
                        dn, an = nxt[g]
                        dn[e] += higher
                        an[e] += lower_D << shift
                lower_D += D[e]
        state = nxt
    v = sum(state[(1 << n)-1][0])  # final comparison must be a descent
    gamma = []
    while v:
        gamma.append(v % (1 << shift))
        v >>= shift
    return tuple(gamma)

def interval_inverse(bits, levels):
    # T_FG=(-x)^d, S_FG=(-1)^d. The twisted kernel is T^{-1}S.
    # Thus H*=(-(bar K))^{-1} solves A H*=T, A=(xT-S)/(x-1).
    # Solve its top column coefficient by coefficient using superset sums.
    n, r = len(bits), len(levels)-1
    # In a corank-h interval each inverse chain term has norm <= 2^h;
    # there are <= 2^h times the number of saturated chains. This bound
    # also covers the intermediate rank sums and all signed updates.
    bound = 1 + sum((j+1)*comb(n,j)*4**(r-j)*perm(n-j,r-j) for j in range(r+1))
    assert bound < 2**63
    work = [np.zeros((len(level), r+1), dtype=np.int64) for level in levels]
    for i in range(r+1):
        work[i][:, r-i] = (-1)**(r-i)
    for j in range(r, 0, -1):
        w = r-j+1
        Z = np.zeros((1 << n, w), dtype=np.int64)
        Z[levels[j]] = work[j][:, :w]
        for b in bits:
            a = Z.reshape(-1, 2, b, w)
            a[:, 0] += a[:, 1]
        for i in range(j):
            d = j-i
            sums = Z[levels[i]]
            if d % 2 == 0:
                sums = -sums
            for t in range(d+1):
                work[i][:, t:t+w] += sums
    return tuple(map(int, work[0][0]))

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a,b in zip(signs, signs[1:]))

z = sp.symbols("z")
base = list(combinations((0,1,2,3), 2)) + list(combinations((0,4,5,6), 2))
first = [(0,1,2), (0,4,8)]
vectors = []
for c in first + sorted((c for c in cases if c not in first), key=lambda c: (len(c),c)):
    braces = [(1+i//3, 4+i%3) for i in c]
    bits, cl, levels, c6, mu = lattice(base + braces)
    r = len(levels)-1
    g = labelled_gamma(bits, cl, r)
    h = interval_inverse(bits, levels)
    expanded = tuple(sum(a*comb(r-1-2*j, i-j) for j,a in enumerate(g)
                         if 0 <= i-j <= r-1-2*j) for i in range(r+1))
    assert h == expanded and g[0] == (-1)**r * mu
    G = sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ)
    Q = G.exquo(G.gcd(G.diff()))
    st = Q.sturm()
    vm = variations([sp.sign(p.LC()) * (-1)**p.degree() for p in st])
    v0 = variations([sp.sign(p.nth(0)) for p in st])
    print("braces", braces, "orbit", cases[c], "flats", sum(map(len, levels)),
          "C6", c6, "gamma", g, "sqfree_deg,V(-inf),V(0)", (Q.degree(), vm, v0),
          "inverse_OK", flush=True)
    if vm-v0 != Q.degree() or c in first:
        print("H* ascending", h[:-1], flush=True)
    vectors.append(g)

print("orbit counts:", {k:sum(len(c)==k for c in cases) for k in (3,4)})
def evaluate(g, x):
    y = 0
    for a in reversed(g):
        y = y*x+a
    return y
points = sorted({-Fraction(2)**k for k in range(-20,11)} | {Fraction(0)})
last = None
for x in points:
    vals = [evaluate(g,x) for g in vectors]
    sign = 1 if min(vals)>0 else -1 if max(vals)<0 else 0
    if sign and sign != last:
        print("common sign", str(x), sign)
        last = sign
```
