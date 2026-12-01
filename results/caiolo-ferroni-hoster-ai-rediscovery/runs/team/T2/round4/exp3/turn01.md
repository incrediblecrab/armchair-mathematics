```python
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import comb
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

edges = [(3*l+i, 3*l+(i+1)%3) for l in range(3) for i in range(3)]
edges += [(3*l+i, 3*(l+1)+i) for l in range(2) for i in range(3)]
adj = [[] for _ in range(9)]
for e, (u, v) in enumerate(edges):
    adj[u].append((v, 1 << e))
    adj[v].append((u, 1 << e))

# Start in the middle-all-negative gauge, then switch column 1.
# The resulting positive tree consists of all verticals and middle edges 01,12.
states = list(product((7, 1, 2, 4), repeat=2))
switch = 3 | (3 << 3) | (3 << 6)
neg = [(a | (7 << 3) | (b << 6)) ^ switch for a, b in states]
N = 1 << 15
masks = np.arange(N)
frame = np.empty((16, N), dtype=np.int8)
lift = np.empty_like(frame)

@lru_cache(None)
def unbalanced(cycles):
    return np.array([any((s & C).bit_count() % 2 for C in cycles)
                     for s in neg], dtype=np.int8)

for A in range(N):
    path = [-1]*9
    c = 0
    ucount = 0
    for root in range(9):
        if path[root] != -1:
            continue
        c += 1
        path[root] = 0
        stack = [root]
        cycles = []
        while stack:
            u = stack.pop()
            for v, bit in adj[u]:
                if not A & bit:
                    continue
                if path[v] == -1:
                    path[v] = path[u] ^ bit
                    stack.append(v)
                elif u < v:
                    C = path[u] ^ bit ^ path[v]
                    if C:
                        cycles.append(C)
        if cycles:
            ucount = ucount + unbalanced(tuple(sorted(cycles)))
    frame[:, A] = 9-c+ucount
    lift[:, A] = 9-c+(ucount > 0)

assert np.all(frame[:, -1] == 9) and np.all(lift[:, -1] == 9)
assert np.all(frame[:, 511] == 9) and np.all(lift[:, 511] == 7)

def flats(rank):
    ok = np.ones(N, dtype=bool)
    for e in range(15):
        b = 1 << e
        ok &= ((masks & b) != 0) | (rank[masks | b] > rank)
    return [masks[ok & (rank == j)] for j in range(10)]

def chow(layers):
    # F[j] holds the coefficients of F*_[bottom,T] for each rank-j flat T.
    F = [np.zeros((len(layer), j+1), dtype=object)
         for j, layer in enumerate(layers)]
    F[0][0, 0] = 1
    H = [0]*10
    for i in range(10):
        for k, v in enumerate(F[i].sum(axis=0)):
            H[9-i+k] += (-1)**(9-i)*v                 # Prop. 4.7
        if i == 9:
            break
        Z = np.zeros((N, i+1), dtype=object)
        Z[layers[i]] = F[i]
        for e in range(15):
            blocks = Z.reshape(-1, 2, 1 << e, i+1)
            blocks[:, 1] += blocks[:, 0]
        for j in range(i+1, 10):
            sub = Z[layers[j]]
            if (j-i) % 2 == 0:
                sub = -sub
            for k in range(j-i+1):                    # Prop. 4.6
                F[j][:, k:k+i+1] += sub
    assert H[9] == 0 and H[:9] == H[8::-1]
    rem = H[:9]
    g = []
    for k in range(5):
        a = rem[k]
        g.append(a)
        for t in range(9-2*k):
            rem[k+t] -= a*comb(8-2*k, t)
    assert not any(rem)
    return tuple(g), tuple(H[:9])

def flag_gamma(layers):
    # Independent Thm. 4.9 check. Each partial flag extends to a maximal
    # chain, and a maximal chain is determined by its ordered cover labels.
    # Thus int64 counts suffice: 15!/6! bounds even the maximal-chain count.
    flags = {}
    for j in range(1, 10):
        T = layers[j][:, None]
        tab = np.ones((len(T), 1 << (j-1)), dtype=np.int64)
        for i in range(1, j):
            U = layers[i]
            incidence = csr_matrix((T & U) == U)
            tab[:, 1 << (i-1):1 << i] = incidence @ flags[i]
        flags[j] = tab
    beta = list(map(int, flags[9][0]))
    for e in range(8):
        for J in range(256):
            if J & (1 << e):
                beta[J] -= beta[J ^ (1 << e)]
    g = [0]*5
    for S in range(128):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[255 ^ S]
    return tuple(g)

z = sp.symbols("z")
def variations(signs):
    s = [int(sp.sign(a)) for a in signs if a != 0]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ)
    Q = P.sqf_part()
    chain = Q.sturm()
    left = variations([f.LC()*(-1)**f.degree() for f in chain])
    right = variations([f.eval(0) for f in chain])
    return P, Q.degree(), left, right

def kind(a, b):
    if a == b == 7:
        return "all/all"
    if 7 in (a, b):
        return "all/single"
    return "same singles" if a == b else "different singles"

rows, polys, gaps = {}, {}, {}
for idx, (a, b) in enumerate(states):
    typ = kind(a, b)
    gap = tuple(map(int, np.bincount(frame[idx]-lift[idx], minlength=3)))
    assert gaps.setdefault(typ, gap) == gap
    for name, rank in (("frame", frame[idx]), ("lift", lift[idx])):
        key = typ, name
        layers = flats(rank)
        g, H = chow(layers)
        P, d, left, right = sturm(g)
        row = tuple(map(len, layers)), g, H, (d, left, right)
        if key not in rows:
            assert flag_gamma(layers) == g
            rows[key], polys[key] = row, P
            print(key, "flat layers", row[0], "gamma", g, "H*", H,
                  "sqf degree,V(-inf),V(0)", row[3], flush=True)
        else:
            assert rows[key] == row
        if left-right < d and min(g) >= 0 and g[0] > 0:
            print("HIT", key, "negative edges",
                  [uv for e, uv in enumerate(edges) if neg[idx] & (1 << e)],
                  "gamma", g, "H*", H, "Sturm chain", P.sqf_part().sturm())
print("rank-gap histograms (0,1,2):", gaps)
print("32 cases; distinct gamma vectors:", len({row[1] for row in rows.values()}))

if all(row[3] == (4, 4, 0) for row in rows.values()):
    boxes = [[(Fraction(p), Fraction(q)) for (p, q), m in
              P.intervals(eps=sp.Rational(1, 10**8))] for P in polys.values()]
    gs = [row[1] for row in rows.values()]
    def cleared(g, x):
        a, b = x.numerator, x.denominator
        return sum(v*a**i*b**(4-i) for i, v in enumerate(g))
    for k in range(3):
        lo = max(box[k][1] for box in boxes)
        hi = min(box[k+1][0] for box in boxes)
        if lo >= hi:
            print("No certified common gap", k+1, lo, hi)
            continue
        dyadic = [-Fraction(2)**e for e in range(-24, 12)
                  if lo < -Fraction(2)**e < hi]
        cut = max(dyadic or [(lo+hi)/2],
                  key=lambda x: min(Fraction(abs(cleared(g, x)), cleared(g, -x))
                                    for g in gs))
        signed = [(-1)**(k+1)*cleared(g, cut) for g in gs]
        assert min(signed) > 0
        print("common cut", cut, "min signed denominator-cleared value", min(signed))
```
