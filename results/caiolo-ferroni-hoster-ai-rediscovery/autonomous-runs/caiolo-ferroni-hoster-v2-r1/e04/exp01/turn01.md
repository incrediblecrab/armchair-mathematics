```python
from math import comb
from fractions import Fraction
from itertools import product
from collections import Counter
import numpy as np
import sympy as sp

def sample(m, n):
    def support(*rows):
        return sum(1 << (i-1) for i in rows)
    extras = [support(1,2), support(2,4,6,7), support(1,3,5,7,8,9)]
    extras += [support(1,2,3)] * m + [support(3,4,5)] * n
    C = np.arange(512)
    R = np.empty((1 << len(extras), 512), dtype=np.int8)
    R[0] = [c.bit_count() for c in range(512)]
    for s in range(1, len(R)):
        b = s & -s
        prev = R[s ^ b]
        R[s] = prev
        rows = extras[b.bit_length()-1]
        while rows:
            h = rows & -rows
            # Match this column to row h: replace it by the coordinate column h.
            np.maximum(R[s], prev[C | h], out=R[s])
            rows ^= h

    rank = R.ravel()
    N = len(rank)
    masks = np.arange(N)
    bits = [1 << i for i in range(9 + len(extras))]
    flat = np.ones(N, dtype=bool)
    for b in bits:
        flat &= ((masks & b) != 0) | (rank[masks | b] > rank)
    levels = [np.flatnonzero(flat & (rank == k)) for k in range(10)]
    assert levels[0].tolist() == [0] and levels[9].tolist() == [N-1]

    # Prop. 4.6, bottom to each flat. Subset zeta sums all lower flats
    # of a given rank; dtype=object keeps every coefficient a Python integer.
    F = np.zeros((N, 10), dtype=object)
    F[0, 0] = 1
    for k in range(9):
        z = np.zeros((N, k+1), dtype=object)
        z[levels[k]] = F[levels[k], :k+1]
        for b in bits:
            v = z.reshape(-1, 2, b, k+1)
            v[:, 1] += v[:, 0]
        for j in range(k+1, 10):
            U = levels[j]
            term = (-1)**(j-k+1) * z[U]
            for d in range(j-k+1):
                F[U, d:d+k+1] += term

    # Both identities of Prop. 4.7, including the diagonal contribution.
    H = [0]*10
    xH = [0]*10
    for k, U in enumerate(levels):
        d = 9-k
        for i, a in enumerate(F[U, :k+1].sum(axis=0)):
            H[i+d] += (-1)**d * int(a)
            xH[i] += (-1)**d * int(a)
    assert H[9] == 0 and xH == [0]+H[:9] and H[:9] == H[8::-1]
    g = []
    for j in range(5):
        g.append(H[j] - sum(g[i]*comb(8-2*i, j-i) for i in range(j)))
    return tuple(g), sum(map(len, levels))

ij = list(product(range(3), repeat=2))
S = {}
for m,n in ij:
    S[m,n], nf = sample(m,n)
    print("sample", (m,n), "flats", nf, "G ascending", S[m,n], flush=True)

D = {}
for i,j in ij:
    D[i,j] = tuple(sum((-1)**(i+j-a-b)*comb(i,a)*comb(j,b)*S[a,b][k]
                       for a in range(i+1) for b in range(j+1)) for k in range(5))
    print("D", (i,j), D[i,j])
assert D[2,2][0] == 11

def actual(m,n):
    return tuple(sum(comb(m,i)*comb(n,j)*D[i,j][k] for i,j in ij) for k in range(5))

t = sp.Symbol("t")
grid = list(range(33)) + [64,256,1024]
hist = Counter()
fail = []
for m,n in product(grid, repeat=2):
    c = actual(m,n)
    assert c[0] > 0 and c[4] > 0
    q = sp.Poly.from_list(c[::-1], t, domain=sp.QQ).sqf_part()
    roots = int(q.count_roots(-sp.oo, 0))
    hist[q.degree(), roots] += 1
    if roots < q.degree():
        fail.append((m,n,c,q.degree(),roots))
print("grid histogram (square-free degree, distinct negative roots):", dict(hist))
print("failures:", len(fail), fail[:3])
print("G(1024,1024) coefficients:", actual(1024,1024), flush=True)

# Look for a single exact separator certificate covering all integer parameters.
def scaled(c, u):
    a,b = u.numerator,u.denominator
    return sum(c[k]*a**k*b**(4-k) for k in range(5))
points = sorted({Fraction(-a,b) for a in range(1,41) for b in range(1,81)},
                key=lambda u: (abs(u.numerator)+u.denominator, u.denominator))
neg, pos = [], []
for u in points:
    vals = [scaled(c,u) for c in D.values()]
    if max(vals) < 0:
        neg.append(u)
    if min(vals) > 0:
        pos.append(u)
for v in pos:
    left = next((u for u in neg if u < v), None)
    right = next((u for u in neg if u > v), None)
    if left is not None and right is not None:
        print("common interior separators:", left, v, right)
        cert = [(c[4], -scaled(c,left), scaled(c,v), -scaled(c,right), c[0])
                for c in D.values()]
        print("componentwise minima of signed, denominator-cleared evaluations:",
              tuple(map(min, zip(*cert))), flush=True)
        break
else:
    print("no common separator triple found in rational search", flush=True)

for m,n in [(3,2),(2,3)]:
    direct,nf = sample(m,n)
    assert direct == actual(m,n)
    print("out-of-sample direct check", (m,n), "flats", nf, "G", direct, flush=True)
```
