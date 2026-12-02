```python
from math import isqrt
from operator import mul
from functools import lru_cache
from itertools import permutations
try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

@lru_cache(maxsize=256)
def entry(n, L):
    # The three rows are [z^0], [z^1], [z^2] of U_n, in ascending t-degree.
    A = [[0] * (L + 1) for _ in range(3)]
    A[0][0] = 1
    for h in range(1, n):
        for k in (2, 1, 0):
            a = A[k]
            for p in range(min(h, L), -1, -1):
                a[p] = ((n - h) * a[p] + (h * a[p-1] if p else 0)
                        + (A[k-1][p] if k else 0))
    return tuple(tuple(map(Z, a)) for a in A)

def times(A, B, L):
    # B has reversed t-coefficient lists, so each dot product is truncated exactly.
    C = [[0] * (L + 1) for _ in range(3)]
    for k in range(3):
        for j in range(3-k):
            a, b, c = A[k], B[j], C[k+j]
            for p in range(L+1):
                c[p] += sum(map(mul, a, b[L-p:]))
    return C

def direct(I, J, ell, p):
    # Independent Leibniz sum: multiply the individual factors of (8.1),
    # not the precomputed matrix entries or subset determinants.
    even = odd = 0
    for perm in permutations(range(len(I))):
        A = [[0] * (p+1) for _ in range(ell+1)]
        A[0][0] = 1
        for i, j in zip(I, perm):
            n = i + J[j]
            for h in range(1, n):
                for k in range(ell, -1, -1):
                    for v in range(p, -1, -1):
                        A[k][v] = ((n-h)*A[k][v] + (h*A[k][v-1] if v else 0)
                                   + (A[k-1][v] if k else 0))
        inversions = sum(a > b for s, a in enumerate(perm) for b in perm[s+1:])
        if inversions % 2:
            odd += A[ell][p]
        else:
            even += A[ell][p]
    return even, odd

def run():
    total = zeros = nonincreasing = layers = 0
    smallest = None
    for r in (4, 5, 6, 7):
        rank_start = total
        for N in (1, 2, 4, 8, 16, 32, 64, 128):
            for d, e in ((1, 3), (3, 1), (2, 5)):
                I = tuple(k + d*(k >= 1) for k in range(r))
                J = tuple(N + k + e*(k == r-1) for k in range(r))
                S = sum(I) + sum(J)
                L = isqrt(4*(S-r))
                inds = {i+j for i in I for j in J}
                rev = {n: tuple(a[::-1] for a in entry(n, L)) for n in inds}

                D = [None] * (1 << r)
                for mask in range(1, 1 << r):
                    row = mask.bit_count()-1
                    if row == 0:
                        D[mask] = entry(I[0]+J[mask.bit_length()-1], L)
                        continue
                    out = [[0]*(L+1) for _ in range(3)]
                    remaining, sign = mask, 1
                    while remaining:
                        j = remaining.bit_length()-1
                        bit = 1 << j
                        term = times(D[mask ^ bit], rev[I[row]+J[j]], L)
                        for k in range(3):
                            for p, v in enumerate(term[k]):
                                out[k][p] += sign*v
                        remaining ^= bit
                        sign = -sign
                    D[mask] = out

                for ell in (1, 2):
                    deg = S-r-ell
                    coeff = D[-1][ell][:min(L, deg)+1]
                    total += len(coeff)
                    layers += 1
                    zeros += coeff.count(0)
                    nonincreasing += any(coeff[p] <= coeff[p-1]
                                         for p in range(1, min(L, deg//2)+1))
                    p = min(range(len(coeff)), key=coeff.__getitem__)
                    record = (int(coeff[p]), I, J, (r+ell, p, deg-p))
                    if smallest is None or record < smallest:
                        smallest = record
                    if coeff[p] < 0:
                        print("NEGATIVE (coefficient,I,J,(x,a,b) exponents):", record, flush=True)
                        E, O = direct(I, J, ell, p)
                        assert E-O == coeff[p]
                        print("Independent even and odd sums:", E, O, flush=True)
                        return

                if (r, N, d, e) == (4, 1, 1, 3):
                    p = isqrt(S-r)
                    for ell in (1, 2):
                        E, O = direct(I, J, ell, p)
                        assert E-O == D[-1][ell][p]
                        print("Cross-check:", I, J, (r+ell, p, S-r-ell-p),
                              "even, odd, difference:", E, O, E-O, flush=True)

                if r == 7 and (d,e) == (1,3) and N >= 16:
                    # Quantify cancellation at growing a-degree against the
                    # identity permutation's positive contribution.
                    diag = entry(I[0]+J[0], L)
                    for i,j in zip(I[1:], J[1:]):
                        diag = times(diag, rev[i+j], L)
                    p = isqrt(S-r)
                    for ell in (1,2):
                        num, den = int(diag[ell][p]), int(D[-1][ell][p])
                        if den > 0:
                            k = num.bit_length()-den.bit_length()
                            if (num << max(0,-k)) < (den << max(0,k)):
                                k -= 1
                            print("N,ell,p,floor(log2(identity/determinant)):",
                                  N, ell, p, k, flush=True)
        print("Rank", r, "complete:", total-rank_start, "coefficients;", zeros,
              "cumulative zeros;", nonincreasing,
              "cumulative layers not strictly increasing through tested first half",
              flush=True)
    print("TOTAL minors, layers, coefficients, zeros:",
          layers//2, layers, total, zeros)
    print("Smallest (coefficient,I,J,(x,a,b) exponents):", smallest)

run()
```
