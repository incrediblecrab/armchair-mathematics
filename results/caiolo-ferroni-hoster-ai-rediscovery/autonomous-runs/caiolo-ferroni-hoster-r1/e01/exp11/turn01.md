```python
from math import comb, gcd
from fractions import Fraction
import numpy as np

def rational_flats(ns):
    vectors = [tuple(int(h == i) for h in range(7)) for i in range(7)]
    for i, n in enumerate(ns):
        for j in range(1, n + 1):
            vectors.append(tuple(int(h == i) + j * int(h == (i+1) % 7)
                                 for h in range(7)))
    N = len(vectors)
    ranks = bytearray(1 << N)

    def visit(mask, start, basis):
        ranks[mask] = len(basis)
        for i in range(start, N):
            v = vectors[i]
            for p, row in basis:
                if v[p]:
                    a, b = row[p], v[p]
                    v = tuple(a*x - b*y for x, y in zip(v, row))
            p = next((h for h, x in enumerate(v) if x), None)
            new = basis
            if p is not None:
                g = gcd(*v) * (1 if v[p] > 0 else -1)
                new = tuple(sorted(basis + ((p, tuple(x//g for x in v)),)))
            visit(mask | (1 << i), i+1, new)
    visit(0, 0, ())
    bits = [1 << i for i in range(N)]
    flats = [m for m, r in enumerate(ranks)
             if all((m & b) or ranks[m | b] > r for b in bits)]
    return ranks, flats

def dual_gamma(ranks, flats):
    # For B_st=(-x)^d, Q=B*(-bar(kappa')) has Q_st=(-1)^d[1+...+x^d].
    # Thus H*=Q^{-1}B. Compute the bottom row A of Q^{-1}.
    A = {0: (1,)}
    for f in sorted(set(flats) - {0}, key=ranks.__getitem__):
        r = ranks[f]
        sums = [[0]*(k+1) for k in range(r)]
        for u, au in A.items():
            if u & f == u:
                s = sums[ranks[u]]
                for j, v in enumerate(au):
                    s[j] += v
        af = [0]*(r+1)
        for k, s in enumerate(sums):
            d = r-k
            for j, v in enumerate(s):
                v *= (-1)**(d+1)
                for h in range(d+1):
                    af[j+h] += v
        A[f] = af
    H = [0]*8
    for u, au in A.items():
        d = 7-ranks[u]
        for j, v in enumerate(au):
            H[d+j] += (-1)**d * v
    assert H[7] == 0 and H[:7] == H[6::-1]
    G = []
    for j in range(4):
        G.append(H[j] - sum(g*comb(6-2*k, j-k) for k, g in enumerate(G)))
    return tuple(G)

def orbit(m):
    return min(sum(((m >> ((s+d*i) % 7)) & 1) << i for i in range(7))
               for s in range(7) for d in (1, -1))

reps = sorted(set(map(orbit, range(128))))
assert len(reps) == 18
rank, flats = rational_flats([1]*7)
binary = {}
for m in reps:
    keep = 127 | (m << 7)
    binary[m] = dual_gamma(rank, {f & keep for f in flats})
assert binary[0] == (1, 114, 720, 272)
C = [list(binary[orbit(m)]) for m in range(128)]
for i in range(7):
    for m in range(128):
        if m & (1 << i):
            C[m] = [a-b for a, b in zip(C[m], C[m ^ (1 << i)])]
print("mask : monomial coefficients of gamma_0,...,gamma_3 (bit i = edge i)")
for m in reps:
    print(m, C[m])

def evaluate(ns):
    weights = [1]
    for n in ns:
        weights += [v*n for v in weights]
    return tuple(sum(w*c[k] for w, c in zip(weights, C)) for k in range(4))

for ns in [(3,2,0,0,0,0,0), (3,0,2,0,0,0,0), (2,1,1,1,1,1,1)]:
    direct = dual_gamma(*rational_flats(ns))
    assert direct == evaluate(ns), (ns, direct, evaluate(ns))
    print("nonbinary direct check", ns, direct)

# Seek common rational sign separators for every monomial cubic at once.
def scaled(c, p, q):
    a,b,d,e = c
    return a*q**3-b*p*q*q+d*p*p*q-e*p**3

for sign in (-1, 1):
    for t in sorted({Fraction(p,q) for q in range(1,81) for p in range(1,81)},
                    key=lambda t: (t.numerator+t.denominator, t)):
        vals = [sign*scaled(c,t.numerator,t.denominator) for c in C]
        if min(vals) >= 0 and vals[0] > 0:
            print("common sign at", -t, "sign", sign, "signed constant", vals[0],
                  "least signed coefficient for nonzero monomials",
                  min(v for v,c in zip(vals,C) if any(c)))
            break

# Expand the complete discriminant, with exact integer coefficients.
def times_gamma(P, k):
    n = P.shape[0]
    out = np.zeros((n+1,)*7, dtype=object)
    for m, c in enumerate(C):
        if c[k]:
            bits = [(m >> i) & 1 for i in range(7)]
            out[tuple(slice(b,b+n) for b in bits)] += c[k]*P
    return out

def product(indices):
    P = np.ones((1,)*7, dtype=object)
    for k in indices:
        P = times_gamma(P,k)
    return P

D = (product((1,1,2,2)) - 4*product((0,2,2,2)) - 4*product((1,1,1,3))
     - 27*product((0,0,3,3)) + 18*product((0,1,2,3)))
print("discriminant coefficients (negative,zero,positive):",
      *(int(np.count_nonzero(op)) for op in (D<0,D==0,D>0)))
print("discriminant constant, minimum positive, maximum:",
      D[(0,)*7], min(D[D>0]), max(D.flat))
if (D<0).any():
    u = tuple(map(int,np.unravel_index(D.argmin(),D.shape)))
    print("most negative coefficient", u, D[u])
```
