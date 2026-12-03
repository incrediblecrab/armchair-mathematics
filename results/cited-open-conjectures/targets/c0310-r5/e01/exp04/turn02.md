```python
from itertools import combinations
from math import factorial, prod

gaps = [*range(4, 49), 64]

def det_integer(A):
    A = [row[:] for row in A]
    prev = 1
    for j in range(len(A)-1):
        pivot = A[j][j]
        assert pivot != 0
        for i in range(j+1, len(A)):
            for h in range(j+1, len(A)):
                v = pivot*A[i][h] - A[i][j]*A[j][h]
                A[i][h], rem = divmod(v, prev)
                assert rem == 0
        prev = pivot
    return A[-1][-1]

def sweep(r):
    d = r-2
    N = max(gaps) + 2*r
    Dmax = r*(r+1) + 2*max(gaps)
    # Every permutation product has degree D and nonnegative coefficients.
    # Its value at 1 is at most (N+1)^D, by (8.4).
    bound = factorial(r)*(N+1)**Dmax
    w = bound.bit_length()+1
    B = 1 << w
    mask = B-1

    # Kronecker packing: M[n] = P_{n+1,1}(1,B), exactly.
    M = []
    for n in range(N+1):
        z = 1
        for h in range(1, n+1):
            z = h*z + (((n+1-h)*z) << w)
        M.append(z)

    # Cache all complementary minors of the first d rows by last-row expansion.
    minors = {0: 1}
    full = (1 << r)-1
    for S in range(1, full+1):
        s = S.bit_count()
        if s > d:
            continue
        sign = (-1)**(s-1)
        bits, acc = S, 0
        while bits:
            bit = bits & -bits
            j = bit.bit_length()-1
            term = minors[S ^ bit]*M[s+1+j]
            acc += term if sign == 1 else -term
            bits ^= bit
            sign = -sign
        minors[S] = acc

    cof = [(p, q, (-1)**(p+q+1)*minors[full ^ (1 << p) ^ (1 << q)])
           for p, q in combinations(range(r), 2)]
    ncoeff = zeros = nonrising = 0
    for m in gaps:
        I = [*range(d), m+d, m+d+1]
        J = list(range(2, r+2))
        D = sum(I)+sum(J)
        assert D == r*(r+1)+2*m
        v = M[m+r:m+2*r+1]
        z = sum(c*(v[p]*v[q+1] - v[q]*v[p+1]) for p, q, c in cof)

        coeff = []
        for k in range(D+1):
            c = z & mask
            if c >= B//2:
                c -= B
            coeff.append(c)
            z = (z-c) >> w
        assert z == 0 and coeff == coeff[::-1]
        assert coeff[0] == (prod(factorial(i+2) for i in I) *
                            prod(j-i for i, j in combinations(I, 2)))
        assert sum(coeff) == det_integer([[(i+j+1)**(i+j) for j in J] for i in I])
        for k, c in enumerate(coeff):
            if c < 0:
                print("NEGATIVE (r,m,k,c):", (r, m, k, c), flush=True)
                print("I =", I, "J =", J, "monomial exponents =", (D-k, k))
                raise SystemExit
        ncoeff += D+1
        zeros += coeff.count(0)
        nonrising += sum(coeff[k] <= coeff[k-1] for k in range(1, D//2+1))
        if (r, m) == (3, 4):
            print("Baseline coefficients from constant to midpoint:", coeff[:D//2+1])
    print("rank", r, "full minors", len(gaps), "coefficients", ncoeff,
          "zeros", zeros, "nonrising steps before midpoint", nonrising, flush=True)
    return ncoeff, zeros, nonrising

stats = [sweep(r) for r in range(3, 11)]
print("Total full minors:", len(stats)*len(gaps),
      "total coefficients, zeros, nonrising steps:", tuple(map(sum, zip(*stats))))
```
