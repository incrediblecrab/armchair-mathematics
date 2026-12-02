```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from sympy import primerange

def K(h):
    return (comb(h-1, 3), 4*comb(h, 3)-2*h+3, comb(h, 2)-1)

def residual(q, m):
    return comb(q*m, 4) - comb(q, 4)*m**4

def from_hist(q, m, hist):
    L = residual(q, m)
    return tuple(sum(count*K(h)[i] for h, count in hist.items())
                 + L*K(4)[i] - K(q*m)[i] for i in range(3))

def moments(q, m):
    assert 3*m-2*q >= 4
    N = q**4-q+m
    S1, S2, S3 = (comb(q, j)*q**(4-j)*m**j for j in (1, 2, 3))
    graph = (S3-S2+S1-N, 4*S3-2*S1+3*N, S2-N)
    L = residual(q, m)
    return tuple(graph[i]+L*K(4)[i]-K(q*m)[i] for i in range(3))

def enumerate_graphs(q, m, keep=False):
    hist, masks = Counter(), set()
    for a, b, c, d in product(range(q), repeat=4):
        pts = [(t, z) for t in range(q)
               if (z := (((d*t+c)*t+b)*t+a) % q) < m]
        if len(pts) >= 4:
            hist[len(pts)] += 1
            if keep:
                mask = sum(1 << (t*m+z) for t, z in pts)
                assert mask not in masks
                masks.add(mask)
    return hist, masks

def from_kernel(q, m, graphs):
    n = q*m
    bits = [1 << i for i in range(n)]
    four = {sum(S) for S in combinations(bits, 4)}
    covered = set()
    for H in graphs:
        for S in combinations([b for b in bits if b & H], 4):
            W = sum(S)
            assert W not in covered
            covered.add(W)
    remaining = four-covered
    assert len(remaining) == residual(q, m)
    blocks = graphs | remaining
    top = (1 << n)-1
    rank = {sum(S): j for j in range(4) for S in combinations(bits, j)}
    rank.update(dict.fromkeys(blocks, 4))
    assert top not in rank
    rank[top] = 5
    mu, Hstar = {0: {0: 1}}, {0: [1]}
    for t in sorted(rank, key=rank.get):
        if not t:
            continue
        r = rank[t]
        if t == top:
            below = iter(mu)
        else:
            pts = [b for b in bits if t & b]
            below = (sum(S) for j in range(r) for S in combinations(pts, j))
        # For each s<t collect mu(s,w) by rank difference, over s<=w<t.
        coeffs = {}
        for w in below:
            for s, val in mu[w].items():
                if s not in coeffs:
                    coeffs[s] = [0]*(r-rank[s])
                coeffs[s][rank[w]-rank[s]] += val
        mu[t] = {t: 1}
        out = [0]*r
        for s, row in coeffs.items():
            mu[t][s] = -sum(row)
            # Reverse chi, sign-twist, divide by x-1, then convolve on the right.
            prefix = 0
            sign = (-1)**len(row)
            for j, v in enumerate(row):
                prefix += v
                for i, z in enumerate(Hstar[s]):
                    out[i+j] -= sign*prefix*z
        Hstar[t] = out
    return Hstar[top], tuple(Counter(rank.values())[j] for j in range(6))

for q in (3, 5, 7, 11, 13):
    m = 8*q//9
    hist, graphs = enumerate_graphs(q, m, keep=q<=5)
    A, B, C = from_hist(q, m, hist)
    if 3*m-2*q >= 4:
        assert (A, B, C) == moments(q, m)
        for j in (1, 2, 3, 4):
            assert sum(v*comb(h, j) for h, v in hist.items()) == comb(q, j)*q**(4-j)*m**j
    print("q,m", q, m, "graph hist", sorted(hist.items()), "residual", residual(q,m),
          "ABC", (A,B,C), "disc", B*B-4*A*C, "R", Fraction(B*B,4*A*C))
    if q <= 5:
        H, ranks = from_kernel(q, m, graphs)
        assert H == [A, 4*A+B, 6*A+2*B+C, 4*A+B, A]
        print("  direct incidence inversion H*, ascending:", H, "flat counts:", ranks)

samples = []
for q0 in primerange(7, 10001):
    q = int(q0)
    m = 8*q//9
    A, B, C = moments(q, m)
    assert min(A,B,C) > 0
    R = Fraction(B*B,4*A*C)
    samples.append((R,q))
    if q in (17, 97, 997, 9973):
        print("q", q, "floor(10^8 R)", 10**8*R//1,
              "floor(10^6 q(R-28/5))", 10**6*q*(R-Fraction(28,5))//1)
print("sweep size", len(samples), "number R<=28/5",
      sum(R <= Fraction(28,5) for R,q in samples), "exact minimum (R,q)", min(samples))
```
