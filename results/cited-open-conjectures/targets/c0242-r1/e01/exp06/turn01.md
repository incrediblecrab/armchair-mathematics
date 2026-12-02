```python
from itertools import combinations
from math import comb, prod
from fractions import Fraction
from collections import Counter
import numpy as np
import sympy as sp

X = sp.Symbol("X")
LIMIT, MAXSPAN = 2**20, 26
PRIMES = (151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233)

def exact_poly(S):
    a, c = S[0], S[-1]
    lin = lambda b: sp.Poly(X + b, X, domain=sp.ZZ)
    left = [lin(0).one]
    right = [left[0]] * (c-a+1)
    for j in range(a, c):
        left.append(left[-1] * lin(-j))
    for j in range(c-1, a-1, -1):
        right[j-a] = right[j-a+1] * lin(j+1)
    return sum(((-1)**s * lin(-2*s*s) * left[s-a] * right[s-a] for s in S),
               sp.Poly(0, X, domain=sp.ZZ))

def support(S, H):
    return sorted({k for s in S for k in (H-1-s, H-s, H-1+s, H+s)})

def certificate(S, H):
    n = 2*H-1
    K = support(S, H)
    assert len(K) == 4*len(S) and K[0] > 0
    left = {k for k in K if k < H}
    # m_j divided by the nonzero integer (-1)^min(K) * binom(n,min(K)).
    w, terms = Fraction(1), []
    for k in range(min(left), max(left)+1):
        if k in left:
            terms.append((k, w))
        w *= Fraction(k-n, k+1)
    moments = []
    for j in range(len(K)):
        moments.append(sum(t * (k**j - (n-k)**j) for k, t in terms))
        if moments[-1]:
            break
    assert moments[-1] and len(moments)-1 >= 5
    print("CERTIFICATE", "S", S, "H", H, "n", n, "support", K,
          "normalized moments starting at j=0", list(map(str, moments)),
          "exact deficit", len(moments)-1, flush=True)

for S0 in [(3, 5, 8), (2, 5, 9, 12)]:
    P0 = exact_poly(S0)
    for H0 in (19, 20):
        n0 = 2*H0-1
        m1 = sum((-1)**k * comb(n0, k) * k for k in support(S0, H0))
        den = H0 * prod(H0+j+1 for j in range(S0[0], S0[-1]))
        assert den*m1 == (-1)**H0 * comb(2*H0, H0-S0[0]) * P0.eval(H0)

def modular_terms(d, p):
    # Rows are a modulo p; columns are H modulo p. Drop the overall sign (-1)^a.
    a = np.arange(p, dtype=np.int32)[:, None]
    h = np.arange(p, dtype=np.int32)[None, :]
    pre = [np.ones((p, p), dtype=np.int32)]
    for j in range(d):
        pre.append(pre[-1] * (h-a-j) % p)
    suf = 1
    terms = [None]*(d+1)
    for j in range(d, -1, -1):
        b = (h - 2*((a+j)**2 % p)) % p
        terms[j] = (((-1)**j * b * pre[j] % p) * suf % p).astype(np.int16)
        if j:
            suf = suf * (h+a+j) % p
    return terms

counts = {3: Counter(), 4: Counter()}
first_p = PRIMES[0]
blocks = np.arange(0, LIMIT+1, first_p, dtype=np.int32)[:, None]
for d in range(4, MAXSPAN+1):
    tables = [modular_terms(d, p) for p in PRIMES]
    for r, gap, amin, margin in ((3, 2, 1, 2), (4, 3, 2, 4)):
        C = counts[r]
        for mid in combinations(range(gap, d-gap+1), r-2):
            J = (0, *mid, d)
            if any(y-x < gap for x, y in zip(J, J[1:])):
                continue
            C["gap_patterns"] += 1
            C["offset_sets"] += LIMIT-amin+1
            for i, (p, T) in enumerate(zip(PRIMES, tables)):
                v = T[0] + T[d] + T[mid[0]]
                if r == 4:
                    v += T[mid[1]]
                z = (v % p == 0)
                ok = np.any(z & np.roll(z, 1, axis=1), axis=1)
                if i == 0:
                    A = (blocks + np.flatnonzero(ok).astype(np.int32)).ravel()
                    A = A[(A >= amin) & (A <= LIMIT)]
                else:
                    A = A[ok[A % p]]
                if not A.size:
                    break
            C["exact_gcds_after_sieve"] += A.size
            for a0 in A:
                S = tuple(int(a0)+j for j in J)
                P = exact_poly(S)
                G = P.gcd(P.shift(-1))
                if G.degree() > 0:
                    C["nonconstant_gcds"] += 1
                    for root in G.ground_roots():
                        if root.is_Integer and int(root) >= max(4097, S[-1]+margin):
                            H = int(root)
                            assert P.eval(H) == P.eval(H-1) == 0
                            C["admissible_hits"] += 1
                            print("CONSECUTIVE ROOTS", S, H, P.eval(H), P.eval(H-1), flush=True)
                            certificate(S, H)
    if d in (12, 20, MAXSPAN):
        print("completed span <=", d, "1 <= a <=", LIMIT,
              {r: dict(C) for r, C in counts.items()}, flush=True)
```
