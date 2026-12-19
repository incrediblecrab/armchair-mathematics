```python
from itertools import combinations
from math import comb, gcd, isqrt, prod
import numpy as np
from sympy import prevprime

P, R = 65537, 160
inv = np.array([0] + [pow(x, -1, P) for x in range(1, P)], dtype=np.int64)
names = ("triples", "singular", "mod_pairs", "mod_interlaced",
         "exact_mirror", "exact_nonmirror", "certificates")
totals = dict.fromkeys(names, 0)
skipped, examples = [], []

def singular_roots(tri, w):
    A, B, C, E = (sum(w[x] * x**j for x in tri) for j in range(4))
    D = A*C - B*B
    assert D > 0
    s, rem = divmod(A*E - B*C, D)
    if rem:
        return None
    h, rem = divmod(B*E - C*C, D)
    if rem or s*s < 4*h:
        return None
    d = isqrt(s*s - 4*h)
    if d*d != s*s - 4*h or (s-d) % 2:
        return None
    return (s-d)//2, (s+d)//2

def search(t, n):
    m = n//2
    W = {}
    b = comb(n, m-R)
    for x in range(-R, R+1):
        W[x] = b
        b = b*(n-m-x)//(m+x+1)
    assert W[0] == comb(n, m) and all(W[x] == W[-x] for x in W)
    common = gcd(*W.values())
    w = {x: b//common for x, b in W.items()}
    ct = dict.fromkeys(names, 0)

    def verify(tri, pair):
        a, b, c = tri
        u, v = pair
        if not (a < u < b < v < c and (u-a) % 2 and (v-a) % 2):
            return
        terms = [w[x]*(x-u)*(x-v) for x in tri]
        if sum(terms) or sum(x*y for x, y in zip(tri, terms)):
            return
        X = (a, u, b, v, c)
        mirror = X == tuple(-x for x in reversed(X))
        ct["exact_mirror" if mirror else "exact_nonmirror"] += 1
        K = tuple(m+x for x in X)
        M = tuple(sum((-1 if k % 2 else 1)*W[k-m]*(n-2*k)**j for k in K)
                  for j in range(4))
        products = {W[x]*prod(abs(x-y) for y in X if y != x) for x in X}
        assert (len(products) == 1) == (M == (0, 0, 0, 0))
        if not any(M):
            ct["certificates"] += 1
            print("CERTIFICATE", n, K, M, flush=True)
        elif not mirror and len(examples) < 8:
            j = next(j for j in range(4) if M[j])
            g = gcd(*(W[x] for x in X))
            examples.append((n, K, j, M[j]//g))

    for parity in (0, 1):
        X = [x for x in W if x % 2 == parity]
        opp = [x for x in W if x % 2 != parity]
        pairs = {((u+v) % P, (u*v) % P): (u, v) for u, v in combinations(opp, 2)}
        assert len(pairs) == comb(len(opp), 2)
        H = np.array([[W[x]*x**j % P for x in X] for j in range(4)], dtype=np.int64)
        J, K = np.triu_indices(len(X), 1)
        H2 = (H[:, J] + H[:, K]) % P
        for i in range(len(X)-2):
            start = J.searchsorted(i+1)
            A, B, C, E = H[:, i, None] + H2[:, start:]
            D = (A*C - B*B) % P
            ct["triples"] += D.size
            exceptional = np.flatnonzero(D == 0)
            ct["singular"] += exceptional.size
            for z in exceptional:
                tri = (X[i], X[J[start+z]], X[K[start+z]])
                pair = singular_roots(tri, w)
                if pair is not None:
                    verify(tri, pair)

            I = inv[D]
            S = ((A*E - B*C)*I) % P
            ix = np.flatnonzero((D != 0) & ((S <= 2*R) | (S >= P-2*R)))
            V = ((B[ix]*E[ix] - C[ix]*C[ix])*I[ix]) % P
            for z, h in zip(ix, V):
                pair = pairs.get((int(S[z]), int(h)))
                if pair is None:
                    continue
                ct["mod_pairs"] += 1
                tri = (X[i], X[J[start+z]], X[K[start+z]])
                if tri[0] < pair[0] < tri[1] < pair[1] < tri[2]:
                    ct["mod_interlaced"] += 1
                    verify(tri, pair)
    assert ct["triples"] == comb(161, 3) + comb(160, 3)
    return ct

print("t n p(n)", *names, flush=True)
for t in range(46, 64):
    n = 4*t*t
    p = int(prevprime(n+2))
    if p > n-3:
        skipped.append((t, n, p))
        continue
    ct = search(t, n)
    print(t, n, p, *(ct[k] for k in names), flush=True)
    for k in names:
        totals[k] += ct[k]
print("prime-excluded (t,n,p):", skipped)
print("totals:", totals)
print("nonmirror structural examples (n, weights, first nonzero j, M_j/gcd of five masses):",
      examples)
```
