```python
from math import comb

def gamma(n, m):
    flags = []
    for mask in range(32):
        a, A, B = 0, 1, 0
        for b in range(1, 6):
            if mask & (1 << (b - 1)):
                new_A = A * comb(n - a, b - a) * m**(b - a)
                new_B = A * comb(n - a, b - 1 - a) if b >= 2 else 0
                if B:
                    new_B += B * comb(n - a + 1, b - a)
                a, A, B = b, new_A, new_B
        flags.append(A + B)
    h = flags[:]
    for i in range(5):
        bit = 1 << i
        for mask in range(32):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    g = [0, 0, 0]
    for S in range(16):
        if not (S & (S << 1)):
            g[S.bit_count()] += h[31 ^ S]
    return tuple(g)

# Independent evaluation from Definitions 2.4, 2.8 and 3.1.
# Z[i,j] is the number of type-j flats above one fixed type-i flat.
def incidence_value(n, m, x):
    types = [('A', 0)]
    for r in range(1, 6):
        types.append(('A', r))
        if r >= 2:
            types.append(('B', r - 1))
    types.append(('T', 0))
    rank = [6 if s == 'T' else a + int(s == 'B') for s, a in types]
    N = len(types)
    Z = [[int(i == j) for j in range(N)] for i in range(N)]
    for i, (s, a) in enumerate(types):
        for j in range(i + 1, N):
            t, b = types[j]
            if t == 'T':
                Z[i][j] = 1
            elif rank[j] > rank[i] and b >= a and not (s == 'B' and t == 'A'):
                Z[i][j] = comb(n - a, b - a) * (m**(b - a) if t == 'A' else 1)
    mu = [[int(i == j) for j in range(N)] for i in range(N)]
    for i in range(N):
        for j in range(i + 1, N):
            mu[i][j] = -sum(mu[i][k] * Z[k][j] for k in range(i, j))
    H = [1] + [0] * (N - 1)
    for j in range(1, N):
        for i in range(j):
            d = rank[j] - rank[i]
            kappa = (-1)**d * sum(mu[i][k] * x**(rank[k] - rank[i]) * Z[k][j]
                                   for k in range(i, j + 1))
            reduced, rem = divmod(kappa, x - 1)
            assert rem == 0
            H[j] += H[i] * reduced
    return H[-1]

def disc(g):
    a, b, c = g
    return b*b - 4*a*c

for n, m in [(6, 3), (6, 4), (7, 3), (6, 25), (25, 3)]:
    g = gamma(n, m)
    for x in range(-4, 2):
        if x != 1:
            assert incidence_value(n, m, x) == sum(
                c * x**k * (1+x)**(5-2*k) for k, c in enumerate(g))
    print("n,m =", (n, m), "gamma =", g, "discriminant =", disc(g))

# Mixed forward differences at (6,3): coefficients in
# binom(n-6,i)*binom(m-3,j). Nonnegative entries and positive
# constant certify positivity on the entire admissible integer quadrant.
grid = [[gamma(6+i, 3+j) for j in range(11)] for i in range(11)]

def diffs(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a, b in zip(v, v[1:])]
    return out

def certificate(f, d):
    rows = [diffs([f(g) for g in row[:d+1]]) for row in grid[:d+1]]
    return list(zip(*(diffs(list(col)) for col in zip(*rows))))

D = certificate(disc, 10)
print("D: minimum Newton coefficient in each row:", [min(row) for row in D])
for k in range(3):
    C = certificate(lambda g: g[k], 5)
    print("g%d: row minima" % k, [min(row) for row in C])

# Look for a smaller certificate: one negative rational that lies
# strictly between the two gamma zeros for the entire family.
for q in range(1, 33):
    C = certificate(lambda g: q*g[1] - g[2] - q*q*g[0], 5)
    if C[0][0] > 0 and min(map(min, C)) >= 0:
        print("common separator t = -1/%d; Newton matrix for -q^2 gamma(t):" % q)
        for row in C:
            print(row)
        break
else:
    print("No common-separator certificate for q=1,...,32")
```
