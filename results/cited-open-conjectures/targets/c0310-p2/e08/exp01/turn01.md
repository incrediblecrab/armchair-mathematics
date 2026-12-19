```python
from math import comb, factorial, prod

M = 62
R = max(r for r in range(1, M + 1) if r * (r - 1) <= M)
W = (2 * factorial(R) * (M + 1)**M).bit_length()
B = 1 << W
half = B // 2
f = [prod(n + 1 - h + h * B for h in range(1, n + 1)) for n in range(M + 1)]
ones = [1]
for d in range(M):
    ones.append((ones[-1] << W) + 1)
bias = [half * u for u in ones]

def columns(r, total, lo=0):
    if r == 1:
        if total >= lo:
            yield (total,)
        return
    for j in range(lo, (total - comb(r, 2)) // r + 1):
        for tail in columns(r - 1, total - j, j + 1):
            yield (j,) + tail

def direct_coefficient(J, k):
    from sympy import Matrix, Poly, symbols
    from sympy.polys.matrices import DomainMatrix
    t = symbols("t")
    r = len(J)
    entries = []
    for n in range(J[-1] + r):
        p = Poly(1, t)
        for h in range(1, n + 1):
            p *= Poly(h*t + n + 1 - h, t)
        entries.append(p.as_expr())
    A = DomainMatrix.from_Matrix(Matrix([[entries[i+j] for j in J] for i in range(r)]))
    return int(Poly(A.domain.to_sympy(A.det()), t).nth(k))

# Independent enumeration count: j_i-i (zero-based) are weakly increasing,
# with sum D-r(r-1), so count partitions into at most r parts.
ways = [[1] + [0]*M]
for r in range(1, R + 1):
    w = ways[-1].copy()
    for s in range(r, M + 1):
        w[s] += w[s-r]
    ways.append(w)

cache = {(): 1}
counts = [0]*(R+1)
positions = [0]*(R+1)
zeros = [0]*(R+1)
fac = [factorial(j) for j in range(M+1)]
sample_J = (0, 1, 2, 3, 4, 5, 6, 13)
print("M, maximum rank, base exponent:", M, R, W, flush=True)

for D in range(M + 1):
    for r in range(1, R + 1):
        excess = D - r*(r-1)
        if excess < 0:
            break
        seen = 0
        for J in columns(r, D - comb(r, 2)):
            seen += 1
            v = 0
            for b, j in enumerate(J):
                term = f[r-1+j] * cache[J[:b] + J[b+1:]]
                v += -term if (r-1-b) % 2 else term

            packed = v + bias[D]
            assert 0 <= packed < 1 << ((D+1)*W)
            c0 = prod(fac[j] for j in J) * prod(y-x for i,x in enumerate(J) for y in J[i+1:])
            assert (packed & (B-1)) - half == c0

            # Each marked bit is the high bit of one biased digit.
            missing = bias[D] & ~packed
            if missing:
                k = ((missing & -missing).bit_length()-1) // W
                c = ((packed >> (W*k)) & (B-1)) - half
                direct = direct_coefficient(J, k)
                assert direct == c < 0
                print("COUNTEREXAMPLE: D, I, J, a exponent, b exponent, coefficient:",
                      D, tuple(range(r)), J, k, D-k, direct, flush=True)
                raise SystemExit

            # All digits are now at least half. Subtracting one from each
            # cannot borrow, and clears its high bit exactly when c_k = 0.
            zeros[r] += (bias[D] & ~(packed - ones[D])).bit_count()
            positions[r] += D+1
            if J == sample_J:
                k = D//2
                c = ((packed >> (W*k)) & (B-1)) - half
                assert direct_coefficient(J, k) == c
                print("Boundary cross-check: D, I, J, k, c_k:",
                      D, tuple(range(r)), J, k, c, flush=True)

            # Retain exactly those minors that can be used by a larger minor.
            new_j = 0
            while new_j in J:
                new_j += 1
            if D + r + new_j <= M:
                cache[J] = v

        assert seen == ways[r][excess], (D, r, seen, ways[r][excess])
        counts[r] += seen

print("rank | consecutive-row minors | coefficient positions | zero | negative")
for r in range(1, R+1):
    print(r, counts[r], positions[r], zeros[r], 0, sep=" | ")
print("TOTAL", sum(counts), sum(positions), sum(zeros), 0, sep=" | ")
print("No negative coefficient through D=62; by the degree-preserving Schur reduction,"
      " any counterexample has D>=63.")
```
