```python
from math import comb, factorial, gcd, lcm, prod
import numpy as np

def exact(n, d):
    q, rem = divmod(n, d)
    assert rem == 0
    return q

def linear(c, h, z=0):
    return [v + h*w for v, w in zip([z]+c, c+[0])]

def evaluate(c, x):
    v = 0
    for z in reversed(c):
        v = x*v + z
    return v

def interpolate(vals, degree):
    v = vals[:degree+1]
    newton = []
    for j in range(degree+1):
        newton.append(exact(v[0], factorial(j)))
        v = [b-a for a, b in zip(v, v[1:])]
    c = [newton[-1]]
    for j in reversed(range(degree)):
        c = linear(c, -j-1, newton[j])
    assert evaluate(c, degree+2) == vals[degree+1]
    return c

def scan(r, k, s, g):
    K = tuple(s+j+g*(j >= k) for j in range(r))
    R, Umax, N = r*(r-1)//2, sum(K), K[-1]+r-1
    deg = [sum(K[-p:]) for p in range(1, 5)]
    idx = np.arange(r)[:, None] + np.array(K)[None, :]
    W = prod(v-w for j, v in enumerate(K) for w in K[:j])
    den = [prod(v-w for w in K if w != v) for v in K]
    d = lcm(*den)
    weights = [exact(d, z) for z in den]

    def sample(x):
        H = lcm(*range(x+1, x+N))
        powers = [(-H)**p for p in range(5)]
        E = [1, 0, 0, 0, 0]
        jets = [[1, 0, 0, 0, 0]]
        for m in range(N):
            if m:
                h = exact(H, x+m)
                for j in range(min(m, 4), 0, -1):
                    E[j] += h*E[j-1]
            v = [z*(x+m+1)**j for j, z in enumerate(E)]
            jets.append([sum(comb(m-j, p-j)*powers[p-j]*v[j] for j in range(p+1))
                         if p <= m else 0 for p in range(5)])
        jets = np.array(jets, dtype=object)

        Y = np.array([x+j for j in K], dtype=object)
        U = np.empty((r, r), dtype=object)
        U[0] = 1
        for i in range(1, r):
            U[i] = U[i-1]*(Y+i-1)
        c = [1]
        for y in Y:
            c = [v-(y+i)*w for i, (v, w) in enumerate(zip([0]+c, c+[0]))]
        rows = []
        for y, w in zip(Y, weights):
            row = [0]*(r-1) + [1]
            for i in range(r-1, 0, -1):
                row[i-1] = c[i] + (i+y)*row[i]
            rows.append([w*z for z in row])
        T = np.array(rows, dtype=object)
        if x == 1:
            assert np.array_equal(T @ U, d*np.eye(r, dtype=object))

        def trprod(A, B):
            return (A*B.T).sum()

        A, B, C = [T @ (U*jets[idx, p]) for p in (1, 2, 3)]
        AA = A @ A
        L = [0, A.trace(), 2*d*B.trace()-AA.trace(),
             3*d*d*C.trace()-3*d*trprod(A, B)+trprod(AA, A),
             4*d**3*trprod(T, U*jets[idx, 4])-4*d*d*trprod(A, C)
             -2*d*d*trprod(B, B)+4*d*trprod(AA, B)-trprod(AA, AA)]
        f, out, tail = [1], [], W
        for p in range(1, 5):
            f.append(exact(sum(L[j]*f[p-j] for j in range(1, p+1)), p))
            tail *= prod(range(x, x+K[-p]))
            out.append(exact(tail*f[p], (d*H)**p))
        return out

    vals = list(zip(*(sample(x) for x in range(1, deg[-1]+3))))
    layers, stats = [], []
    for p in range(1, 5):
        c = interpolate(vals[p-1], deg[p-1])
        for n in K[:-p]:
            for h in range(n):
                c = linear(c, h)
        assert len(c) == Umax+1 and c[-1] == W*comb(R, p)
        layers.append(c)
        pos = [i for i, z in enumerate(c) if z > 0]
        neg = [i for i, z in enumerate(c) if z < 0]
        stats.append((len(pos), c.count(0), len(neg), min(pos), max(pos)))
        if neg:
            u = neg[0]
            print("CANDIDATE", tuple(range(r)), K, (u,p,R+Umax-u-p), c[u], flush=True)

    # Independent determinant from (8.1) at an unused x and a=t modulo t^5.
    x, t = deg[-1]+5, 1000000007
    m = t**5
    P = [1]
    for n in range(1, N+1):
        v = x
        for h in range(1, n):
            v = v*(x+h*t+n-h) % m
        P.append(v)
    M = [[P[i+j] for j in K] for i in range(r)]
    det = 1
    for i in range(r):
        det = det*M[i][i] % m
        inv = pow(M[i][i], -1, m)
        for j in range(i+1, r):
            v = M[j][i]*inv % m
            for h in range(i+1, r):
                M[j][h] = (M[j][h]-v*M[i][h]) % m
    pred = W*prod(prod(range(x, x+n)) for n in K)
    pred += sum(t**p*evaluate(c, x) for p, c in enumerate(layers, 1))
    assert det == pred % m
    print("(r,k,s,g)", (r,k,s,g), "(positive,zero,negative,first+,last+) by p:", stats, flush=True)
    if s == 0 and g == 2*r:
        u = Umax-7
        z = layers[3][u]
        h = gcd(z, W)
        print("sample K", K, "(u,p,q)", (u,4,R+Umax-u-4),
              "coefficient / Vandermonde(K) =", z//h, "/", W//h, flush=True)
    return stats

# Positive counts per layer, transcribed from the eleven completed (r,k) batches.
prior = {
    12: [188,320,199,331, 128,200,139,211, 68,80,79,91],
    16: [346,586,361,601, 234,362,249,377, 122,138,137,153],
    20: [552,932,571,951, 372,572,391,591, 192,212,211,231],
    24: [806,1358,829,1381, 542,830,565,853],
}
totals = {}
for r, counts in prior.items():
    totals[r] = [4*sum(counts), 4*sum(r-1+(i%4)//2 for i in range(len(counts))), 0]
for s in (0, 1):
    for g in (24, 48):
        for result in scan(24, 23, s, g):
            for i in range(3):
                totals[24][i] += result[i]
print("By rank (positive, zero, negative) for 0 <= u <= sum(K):", totals)
print("All 48 minors, 192 layers:", tuple(map(sum, zip(*totals.values()))))
```
