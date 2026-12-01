```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import comb
import time
import numpy as np
import sympy as sp

start = time.monotonic()
x = sp.Symbol("x")
one = np.array([1], dtype=np.int64)
full = 511

def subsets(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t - 1) & s

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def width(r):
    return 1 << max(0, r - 1)

# A homogeneous vector counts chains from bottom to top by internal rank set.
# In a product, split each rank jump between the two factors, allowing zero.
@lru_cache(None)
def split_indices(a, b):
    ia, ib, offsets = [], [], []
    for mask in range(width(a + b)):
        ends = [i + 1 for i in bits(mask)] + [a + b]
        jumps = [v - u for u, v in zip([0] + ends, ends)]
        offsets.append(len(ia))
        def rec(i, u, v, p, q):
            if i == len(jumps):
                ia.append(p)
                ib.append(q)
                return
            j = jumps[i]
            for t in range(max(0, j - (b - v)), min(j, a - u) + 1):
                U, V = u + t, v + j - t
                rec(i + 1, U, V,
                    p | ((1 << (U - 1)) if t and U < a else 0),
                    q | ((1 << (V - 1)) if t < j and V < b else 0))
        rec(0, 0, 0, 0, 0)
    return tuple(np.asarray(z, dtype=np.intp) for z in (ia, ib, offsets))

def mul(a, A, b, B):
    if not a:
        return A[0] * B
    if not b:
        return B[0] * A
    I, J, starts = split_indices(a, b)
    return np.add.reduceat(A[I] * B[J], starts)

class Skeleton:
    def __init__(self, edges):
        self.edges = edges
        m = len(edges)
        n = 1 << m
        self.parts = [tuple(1 << v for v in range(9))]
        self.conn = defaultdict(list)
        self.induced = [sum(1 << i for i, (u, v) in enumerate(edges)
                            if (W >> u) & (W >> v) & 1) for W in range(512)]
        support = [0] * n
        rank = [0] * n
        closure = [0] * n
        self.graphflag = [one]
        self.cycles = []
        for S in range(1, n):
            bit = S & -S
            e = bit.bit_length() - 1
            u, v = edges[e]
            prev = S ^ bit
            P = self.parts[prev]
            a, b = P[u], P[v]
            Q = P if a == b else tuple(a | b if t in (a, b) else t for t in P)
            self.parts.append(Q)
            r = rank[S] = rank[prev] + int(a != b)
            W = support[S] = support[prev] | (1 << u) | (1 << v)
            closure[S] = sum(1 << i for i, (j, k) in enumerate(edges) if Q[j] == Q[k])
            if Q[u] == W:
                self.conn[W].append(S)
                if S.bit_count() == W.bit_count():
                    adj = defaultdict(list)
                    for i in bits(S):
                        j, k = edges[i]
                        adj[j].append((k, i, 1))
                        adj[k].append((j, i, -1))
                    if all(len(ns) == 2 for ns in adj.values()):
                        walk, w, last = [], u, -1
                        while True:
                            w, last, sign = next(t for t in adj[w] if t[1] != last)
                            walk.append((last, sign))
                            if w == u:
                                break
                        self.cycles.append((S, walk))
            F = np.zeros(width(r), dtype=np.int64)
            F[0] = 1
            for T in subsets(S):
                if T and T != S and (closure[T] & S) == T:
                    d = width(rank[T])
                    F[d:2*d] += self.graphflag[T]
            self.graphflag.append(F)

    def partition_sums(self, containing):
        # A nonzero connected block has a projective potential; Möbius-invert
        # on extra internal edges to count its EXACT tight simple graph.
        block = {1 << i: one for i in range(9)}
        for W, masks in self.conn.items():
            f = {S: containing(S) for S in masks}
            for i in bits(self.induced[W]):
                b = 1 << i
                for S in masks:
                    if not S & b:
                        f[S] -= f[S | b]
            assert min(f.values()) >= 0
            B = np.zeros(width(W.bit_count() - 1), dtype=np.int64)
            for S, c in f.items():
                if c:
                    B += c * self.graphflag[S]
            if B[0]:
                block[W] = B
        Y = [{0: one}]
        for V in range(1, 512):
            sums = {}
            anchor = V & -V
            for T in subsets(V ^ anchor):
                W = T | anchor
                if W not in block:
                    continue
                a = W.bit_count() - 1
                for b, B in Y[V ^ W].items():
                    val = mul(a, block[W], b, B)
                    if a + b in sums:
                        sums[a + b] += val
                    else:
                        sums[a + b] = val
            Y.append(sums)
        return Y

    def flags(self, Y, marks):
        # In a flat, Z is the set of forced-zero vertex potentials.
        # Its restriction is the full induced marked matroid on Z.
        X = {0: one}
        for V in range(1, 512):
            if any(not (component & marks) for component in
                   {self.parts[self.induced[V]][i] for i in bits(V)}):
                # Here only the center can be unmarked. A mark-free induced
                # component is consequently an isolated vertex, hence balanced.
                continue
            r = V.bit_count()
            F = np.zeros(width(r), dtype=np.int64)
            for Z in subsets(V):
                if Z == V or Z not in X:
                    continue
                a = Z.bit_count()
                for b, B in Y[V ^ Z].items():
                    d = a + b
                    off = (1 << (d - 1)) if d else 0
                    F[off:off + width(d)] += mul(a, X[Z], b, B)
            assert F[0] == 1
            X[V] = F
        return X[full]

def invariant(flags):
    beta = flags.copy()
    for i in range(8):
        A = beta.reshape(-1, 2, 1 << i)
        A[:, 1, :] -= A[:, 0, :]
    assert beta.min() >= 0
    G = [0] * 5
    for S in range(128):
        if not (S & (S << 1)):
            G[S.bit_count()] += int(beta[255 ^ S])
    H = tuple(sum(g * comb(8 - 2*i, j - i) for i, g in enumerate(G)
                  if i <= j <= 8-i) for j in range(9))
    return tuple(G), H

@lru_cache(None)
def sturm(H):
    a = sp.Poly.from_list(list(reversed(H)), x, domain=sp.ZZ)
    seq = [a, a.diff()]
    while True:
        b = seq[-1]
        c = -seq[-2].prem(b if b.LC() > 0 else -b)
        if c.is_zero:
            break
        seq.append(c.primitive()[1])
    def variations(vals):
        signs = [1 if v > 0 else -1 for v in vals if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (variations([p.LC() * (-1)**p.degree() for p in seq]),
            variations([p.eval(0) for p in seq]))

paths = [(0,2,3,1), (0,4,5,1), (0,6,7,8,1)]
theta = Skeleton([edge for p in paths for edge in zip(p, p[1:])])
term = sum(1 << i for i, (u,v) in enumerate(theta.edges) if v == 1)
def theta_count(S, k, h):
    # Removing t separates groups of terminal tails forced to have equal gain.
    P = theta.parts[S & ~term]
    groups = Counter(P[theta.edges[i][0]] for i in bits(S & term))
    n = 1
    for size in groups.values():
        n *= (2*k, k, h)[size - 1]
    return n

theta_G = {}
for k in range(4):
    for h in range(k + 1):
        Y = theta.partition_sums(lambda S: theta_count(S, k, h))
        flags = theta.flags(Y, full)
        G, H = invariant(flags)
        theta_G[k,h] = G
        print("theta", k, h, "G", G, "H", H, "V", sturm(H),
              "maximal_chains", int(flags[-1]), flush=True)

def diff(A, B):
    return tuple(a-b for a,b in zip(A,B))
def add(A, B):
    return tuple(a+b for a,b in zip(A,B))

D = [theta_G[k,0] for k in range(4)]
C = []
while D:
    C.append(D[0])
    D = [diff(b,a) for a,b in zip(D,D[1:])]
B = diff(theta_G[1,1],theta_G[1,0])
for (k,h), G in theta_G.items():
    assert G == tuple(sum(comb(k,j)*C[j][i] for j in range(4)) + h*B[i]
                      for i in range(5))
print("theta binomial coefficients C0,C1,C2,C3", C, "h coefficient", B, flush=True)

# The block containing t is the only factor that can depend on gains.
# Consequently the interpolation above is exact globally: degree <=3 in k,
# plus a constant multiple of h (which uses all three terminal tails).
polys = [C[0], C[1], add(C[1], B), C[2], C[3]]
def value(G,z):
    p,q = z.numerator,z.denominator
    return sum(c*(-p)**i*q**(4-i) for i,c in enumerate(G))
zs = sorted({Fraction(j, 2**e) for e in range(13) for j in range(1,257)})
cert = [Fraction(0)]
for j in range(1,5):
    candidates = [z for z in zs if z > cert[-1] and
                  all((-1)**j*value(p,z) > 0 for p in polys if any(p))]
    if not candidates:
        break
    cert.append(min(candidates,key=lambda z:(z.denominator,z.numerator)))
print("theta common sign certificate", cert,
      [[value(p,z) for z in cert] for p in polys], flush=True)

grid = Skeleton([(3*r+c, 3*r+c+1) for r in range(3) for c in range(2)] +
                [(3*r+c, 3*r+c+3) for r in range(2) for c in range(3)])
classes = defaultdict(list)
for exps in product((-1,0,1), repeat=4):
    e = (0,)*6 + (0,exps[0],exps[1],0,exps[2],exps[3])
    bad = tuple(mask for mask,walk in grid.cycles if sum(s*e[i] for i,s in walk))
    classes[bad].append(exps)
print("grid", len(grid.cycles), "simple cycles;", len(classes),
      "labelled balance patterns; elapsed", round(time.monotonic()-start,1), flush=True)
grid_stats = defaultdict(Counter)
grid_values = defaultdict(list)
for bad, assignments in classes.items():
    Y = grid.partition_sums(lambda S: int(all(S & c != c for c in bad)))
    balanced = len(grid.cycles)-len(bad)
    for center in (0,1):
        if center and not balanced:
            continue
        flags = grid.flags(Y, full if center else full ^ (1 << 4))
        G,H = invariant(flags)
        v = sturm(H)
        grid_stats[center][v] += len(assignments)
        grid_values[center].append((G,assignments[0],balanced))
        if v[0]-v[1] != 8 or assignments[0] in ((0,0,0,0),(-1,-1,-1,-1)):
            print("grid instance", assignments[0], "center", center, "balanced", balanced,
                  "G", G, "H", H, "V", v, flush=True)
for center in (0,1):
    vals = grid_values[center]
    print("grid summary center", center, "Sturm histogram", dict(grid_stats[center]),
          "distinct H",len({g for g,e,b in vals}),
          "gamma ranges",[(min(g[i] for g,e,b in vals), max(g[i] for g,e,b in vals))
                          for i in range(5)], flush=True)
print("elapsed", round(time.monotonic()-start,1))
```
