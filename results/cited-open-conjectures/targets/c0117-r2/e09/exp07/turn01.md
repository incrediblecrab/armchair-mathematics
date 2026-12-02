```python
from math import comb, factorial, prod
from fractions import Fraction

def deficit_row(s, R):
    assert s >= 2*R and s > 0
    # Exact RSK hook-square sum over (s-j, mu), mu a partition of j.
    # First-row Jacobi-Trudi expansion gives dimension
    # sum_a (-1)^(j-a) C(s,a) f^(mu/(1^(j-a))).
    # In its square, summed over mu, the Gram factor at (a,b) is
    # sum_k C(a,k) C(b,k) k! over 0<=k<=min(a,b), a+b-k<=j,
    # by the Young-lattice identity DU-UD=I. Vandermonde sums a,b.
    c = [comb(s, k)**2 * factorial(k) for k in range(R+1)]
    return [sum((-1 if (j-k) % 2 else 1) * c[k] * comb(2*s-2*k-1, j-k)
                for k in range(j+1)) for j in range(R+1)]

def partitions(j, cap):
    if not j:
        yield ()
    for v in range(min(j, cap), 0, -1):
        for rest in partitions(j-v, v):
            yield (v,) + rest

def direct_hooks(s, j):
    total = 0
    for tail in partitions(j, j):
        shape = (s-j,) + tail
        hooks = prod(width-c + sum(v > c for v in shape[i+1:])
                     for i, width in enumerate(shape) for c in range(width))
        f, rem = divmod(factorial(s), hooks)
        assert rem == 0
        total += f*f
    return total

assert deficit_row(36, 18) == [direct_hooks(36, j) for j in range(19)]

cases = []
for t in range(24, 33):
    m, r = t*t, 2*t+1
    rows = {s: deficit_row(s, r) for s in range(m-1, m+r+1)}
    masses = []
    for g in range(r):
        w = [rows[m-1][r-1-b]*rows[m+g][b] for b in range(r)]
        masses.append(Fraction(sum(w[:g+1]), sum(w)))
    star = next(g for g, mass in enumerate(masses) if 2*mass >= 1)
    gaps = list(range(max(0, star-2), min(r, star+3)))
    margins = []
    for g in gaps:
        n, d = m+g, 2*m+g-r
        A = sum(rows[m-1][r-b]*rows[n+1][b] for b in range(r+1))
        B = sum(rows[m][r-b]*rows[n][b] for b in range(r+1))
        rel = Fraction(A-B, B)
        cases.append((rel, t, g, m, n, d, A, B))
        margins.append(10**9 * rel // 1)
        if A <= B:
            print("NONPOSITIVE m,n,d,A,B,D:", m, n, d, A, B, A-B)
    print("t, g*, floor(mass*1e6) before/at, gaps, floor(1e9 D/B):",
          t, star, [10**6*masses[g]//1 for g in (star-1, star) if g >= 0],
          gaps, margins)

print("negative/equal/positive:", [sum((A>B)-(A<B) == sign
      for _, _, _, _, _, _, A, B in cases) for sign in (-1, 0, 1)])
rel, t, g, m, n, d, A, B = min(cases)
print("minimum D/B: t,g,m,n,d =", t, g, m, n, d)
print("A =", A, "\nB =", B, "\nD =", A-B)
```
