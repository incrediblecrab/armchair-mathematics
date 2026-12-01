```python
from collections import defaultdict
from itertools import combinations
from math import prod
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

def shapes(n):
    states = [(0, ())]
    for i in range(n):
        b = 1 << i
        nxt = []
        for z, p in states:
            nxt.extend(((z | b, p), (z, p + (b,))))
            for h in range(len(p)):
                nxt.append((z, p[:h] + (p[h] | b,) + p[h+1:]))
        states = nxt
    return states

allsh = [shapes(k) for k in range(8)]
levels = [[s for s in allsh[7] if 7-len(s[1]) == r] for r in range(8)]
index = [{s: i for i, s in enumerate(L)} for L in levels]
entries = defaultdict(lambda: ([], []))
for j in range(1, 7):
    for col, (z, p) in enumerate(levels[j]):
        k = len(p)
        union = [0] * (1 << k)
        for h in range(1, 1 << k):
            b = h & -h
            union[h] = union[h ^ b] | p[b.bit_length()-1]
        for absorbed, groups in allsh[k]:
            r = 7-len(groups)
            if r == j:
                continue
            U = (z | union[absorbed], tuple(union[h] for h in groups))
            e = union[absorbed].bit_count() - absorbed.bit_count()
            rows, cols = entries[r, j, e]
            rows.append(index[r][U])
            cols.append(col)

inc = defaultdict(list)
for (r, j, e), (rows, cols) in entries.items():
    M = csr_matrix((np.ones(len(rows), dtype=np.int64), (rows, cols)),
                   shape=(len(levels[r]), len(levels[j])))
    inc[r].append((j, e, M))

inside = list(combinations(range(3), 2)) + list(combinations(range(3, 7), 2))
bridges = [(i, 3+(i+s)%3) for i in range(3) for s in range(2)]
m = sp.Symbol("m")
classes = defaultdict(list)

def evaluate(v, h):
    return sum(int(a)*h**i for i, a in enumerate(v))

def compute(mask):
    edges = inside + [b for i, b in enumerate(bridges) if mask >> i & 1]
    adj = [0]*7
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    connected = [False]*128
    independent = [True]*128
    for h in range(1, 128):
        b = h & -h
        independent[h] = independent[h ^ b] and not (adj[b.bit_length()-1] & (h ^ b))
        reached = frontier = b
        while frontier:
            v = frontier & -frontier
            new = h & adj[v.bit_length()-1] & ~reached
            reached |= new
            frontier = (frontier ^ v) | new
        connected[h] = reached == h

    # F[r][U,S,e] counts flags of proper ranks S below a fixed labelled U,
    # by the exponent e of m. The unsigned entries are bounded by the
    # number of maximal chains of the partition lattice on eight points.
    F = {}
    for r in range(1, 8):
        A = np.zeros((len(levels[r]), 1 << (r-1), 7), dtype=np.int64)
        A[:, 0, 0] = 1
        for j, e, M in inc[r]:
            w = 1 << (j-1)
            term = (M @ F[j].reshape(len(levels[j]), -1)).reshape(len(levels[r]), w, 7)
            if e:
                assert not np.any(term[:, :, 7-e:])
            A[:, w:2*w, e:] += term[:, :, :7-e]
        valid = np.array([all(connected[b] for b in p) for z, p in levels[r]])
        A[~valid] = 0
        F[r] = A

    f = F[7][0]
    assert tuple(f[1]) == (7, len(edges), 0, 0, 0, 0, 0)
    beta = f.copy()
    for i in range(6):
        for S in range(64):
            if S >> i & 1:
                beta[S] -= beta[S ^ (1 << i)]
    G = np.zeros((4, 7), dtype=np.int64)
    for S in range(32):
        if not (S & (S << 1)):
            G[S.bit_count()] += beta[63 ^ S]
    assert tuple(G[:, 0]) == (1, 114, 720, 272)

    # Independent characteristic-polynomial check: gamma_0=(-m)^7 P_G(-1/m),
    # where P_G is the base graph's chromatic polynomial in falling factorials.
    N = [0]*8
    for z, p in allsh[7]:
        if z == 0 and all(independent[b] for b in p):
            N[len(p)] += 1
    for h in range(1, 8):
        check = sum((-1)**(7+k)*N[k]*h**(7-k)*prod(1+i*h for i in range(k))
                    for k in range(8))
        assert evaluate(G[0], h) == check
    return tuple(tuple(map(int, row)) for row in G)

for mask in range(64):
    classes[compute(mask)].append(mask)

def poly(v):
    return sp.Poly.from_list(v[::-1], gens=m, domain=sp.ZZ)

print("bridge bit order (0-based):", bridges)
print("distinct polynomial tuples:", len(classes), "of", sum(map(len, classes.values())))
disc_at_one = []
for G, masks in classes.items():
    a, b, c, d = map(poly, G)
    D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    roots = D.intervals(inf=1, eps=sp.Rational(1, 16)) if not D.is_zero else "identically zero"
    shifted = D.shift(1).all_coeffs()
    positive_gamma = all(min(P.shift(1).all_coeffs()) > 0 for P in (a,b,c,d))
    disc_at_one.append((int(D.eval(1)), masks[0]))
    print("masks", masks, "Gamma(1) coefficients", tuple(sum(row) for row in G),
          "deg_m(discriminant)", D.degree(), "D(1)", D.eval(1),
          "D roots on [1,infty)", roots, "shifted D min", min(shifted),
          "all shifted gamma coefficients positive", positive_gamma)
    if masks[0] in (0, 63) or roots or not positive_gamma:
        print("  Gamma coefficient rows in ascending powers of m:", G)
print("extreme D(1) (value, representative mask):", min(disc_at_one), max(disc_at_one))
```
