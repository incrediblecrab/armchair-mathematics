```python
from math import gcd
import numpy as np
import sympy as sp

# Bits 0..6: spokes. Bits 7..13: rims. Bits 14..16: generic columns.
# For fixed rims, each rim component without a selected spoke leaves
# exactly one free coordinate in the kernel of the transposed matrix.
spokes = np.arange(128)
rank = np.empty(1 << 14, dtype=np.int8)
for rims in range(128):
    components = [{i} for i in range(7)]
    for i in range(7):
        if rims >> i & 1:
            a = next(c for c in components if i in c)
            b = next(c for c in components if (i + 1) % 7 in c)
            if a is not b:
                a.update(b)
                components.remove(b)
    missing = sum((spokes & sum(1 << i for i in c)) == 0 for c in components)
    rank[rims * 128:(rims + 1) * 128] = 7 - missing

# A minor involving the new column is D_i + t D_{i+1}.
# Over the rational function field it vanishes iff both coefficients vanish.
for i in range(3):
    A = np.arange(len(rank))
    with_new = np.maximum(rank[A | (1 << i)], rank[A | (1 << (i + 1))])
    rank = np.concatenate((rank, with_new))

xs = np.arange(-3, 4, dtype=np.int64)
W = [(-1)**d * sum(xs**k for k in range(d + 1)) for d in range(8)]
assert 2**7 * 17**7 * 4**7 < 2**63  # bounds the weighted chain sums below
corners = {}

for mask in range(8):
    E = (1 << 14) - 1 | (mask << 14)
    A = np.arange(1 << 17, dtype=np.int32)
    A = A[(A & E) == A]
    closed = np.ones(len(A), dtype=bool)
    for i in range(17):
        b = 1 << i
        if E & b:
            closed &= ((A & b) != 0) | (rank[A | b] > rank[A])
    flats = A[closed]
    levels = [flats[rank[flats] == j] for j in range(8)]
    assert levels[0].tolist() == [0] and levels[7].tolist() == [E]

    # alpha[j][F,T] counts chains below F with precisely the ranks T.
    # Independently compute the bottom row of W^{-1} at seven integers:
    # U_st=(-x)^d, V_st=(-1)^d, K=U^{-1}V, W=(V-xU)/(1-x).
    # Thus -bar(K)^{-1}=W^{-1}U directly from Definitions 2.4 and 3.1.
    alpha = [None]
    invrow = [np.ones((1, len(xs)), dtype=np.int64)]
    for j in range(1, 8):
        f = np.ones((len(levels[j]), 1 << (j - 1)), dtype=np.int64)
        v = np.zeros((len(levels[j]), len(xs)), dtype=np.int64)
        for i in range(j):
            inc = ((levels[j][:, None] & levels[i]) == levels[i]).astype(np.int64)
            v -= (inc @ invrow[i]) * W[j - i]
            if i:
                b = 1 << (i - 1)
                f[:, b:2*b] = inc @ alpha[i]
        alpha.append(f)
        invrow.append(v)
    H = sum(invrow[i].sum(axis=0) * (-xs)**(7-i) for i in range(8))

    beta = list(map(int, alpha[7][0]))
    for i in range(6):
        for T in range(64):
            if T & (1 << i):
                beta[T] -= beta[T ^ (1 << i)]
    g = [0] * 4
    for S in range(32):  # stable subsets of ranks 1..5, Theorem 4.9
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[63 ^ S]
    assert H.tolist() == [
        sum(g[k] * x**k * (1+x)**(6-2*k) for k in range(4))
        for x in map(int, xs)
    ]
    corners[mask] = g
    print("corner", tuple((mask >> i) & 1 for i in range(3)),
          "flats by rank", list(map(len, levels)), "gamma", g, flush=True)

# Multilinear corner differences, followed by (n1,n2,n3)=(m,m^2,m).
diff = {s: v.copy() for s, v in corners.items()}
for i in range(3):
    for s in range(8):
        if s & (1 << i):
            diff[s] = [a-b for a,b in zip(diff[s], diff[s ^ (1 << i)])]
C = [[0]*4 for _ in range(5)]
for s, v in diff.items():
    d = (s & 5).bit_count() + 2*((s >> 1) & 1)
    C[d] = [a+b for a,b in zip(C[d], v)]
m, y = sp.symbols("m y")
G = sum(C[d][k]*m**d*y**k for d in range(5) for k in range(4))
print("rows [m^0]G through [m^4]G, ascending y:", C)
D = sp.Poly(sp.discriminant(G, y), m)
print("discriminant degree, constant, leading:", D.degree(), D.TC(), D.LC())
print("discriminant coefficient signs, ascending m:",
      [sp.sign(D.nth(i)) for i in range(D.degree()+1)])
roots = D.intervals(inf=0, eps=sp.Rational(1, 32))
print("nonnegative discriminant root intervals:", roots)
samples = {0}
for (a,b), mult in roots:
    samples.update(n for n in range(int(sp.floor(a))-1, int(sp.ceiling(b))+2) if n >= 0)
for n in sorted(samples):
    if D.eval(n) < 0:
        print("WITNESS m =", n, "G =", G.subs(m,n).expand(), "disc =", D.eval(n))
        break

# Look for a shorter certificate than the discriminant: two fixed rational
# separators with strict opposite signs for every m >= 0.
pos, neg = [], []
for b in range(1, 33):
    for a in range(1, 16*b+1):
        if gcd(a,b) != 1:
            continue
        v = [sum(row[k]*(-a)**k*b**(3-k) for k in range(4)) for row in C]
        item = (a+b, sp.Rational(-a,b), v)
        if v[0] > 0 and min(v) >= 0:
            pos.append(item)
        if v[0] < 0 and max(v) <= 0:
            neg.append(item)
pair = min(((p[0]+q[0],p,q) for p in pos for q in neg if p[1] < q[1]),
           default=None)
if pair:
    for _, t, v in pair[1:]:
        print("separator", t, "coefficients of denominator^3 * G(m,t):", v)
```
