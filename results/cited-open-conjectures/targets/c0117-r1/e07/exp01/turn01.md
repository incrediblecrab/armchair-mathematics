```python
from math import comb, factorial, prod
from fractions import Fraction

def next_layer(layer):
    out = {}
    for shape, f in layer.items():
        for i, a in enumerate(shape):
            if i == 0 or shape[i-1] > a:
                child = shape[:i] + (a+1,) + shape[i+1:]
                out[child] = out.get(child, 0) + f
        child = shape + (1,)
        out[child] = out.get(child, 0) + f
    return out

def F(s, r):
    ans = 0
    for j in range(min(s, r)+1):
        a, b = 2*(s-j)-1, r-j
        c = 1 if a == -1 else (-1)**b * comb(a, b)
        ans += comb(s, j)**2 * factorial(j) * c
    return ans

N = 50
R = []
layer = {(): 1}
stable_checks = 0
for s in range(N+1):
    row = [0]*(s+1)
    for shape, f in layer.items():
        row[s-(shape[0] if shape else 0)] += f*f
    assert sum(row) == factorial(s)
    R.append(row)
    for r in range(s//2+1):
        assert row[r] == F(s, r), ("stable formula", s, r, row[r], F(s, r))
        stable_checks += 1
    if s < N:
        layer = next_layer(layer)
del layer
print("Full RSK rows through s =", N, "; stable coefficient equalities:", stable_checks)

growth_checks = 0
min_normalized = None
min_slack_r2 = None
min_bracket = None
for n in range(4, N+1):
    for r in range(1, (n-2)//2+1):
        k = n-r
        A, B = R[n][r], R[n-1][r-1]
        lower = Fraction(n*n*(k-r+1)**2, r*(k-r+2)**2)
        ratio = Fraction(A, B)
        assert ratio >= lower > n, ("growth", n, r, ratio, lower)
        min_normalized = min(min_normalized or (ratio/n, n, r), (ratio/n, n, r))
        if r >= 2:
            q = (ratio/lower, n, r)
            min_slack_r2 = min(min_slack_r2 or q, q)
        bracket = 2*A-(2*n-1)*B  # m=n minimizes the bracket for fixed n,r
        assert bracket > 0
        q = (bracket, n, r)
        min_bracket = min(min_bracket or q, q)
        growth_checks += 1
print("Growth checks:", growth_checks, "; min actual ratio / n:", min_normalized)
print("Min actual / proposed bound for r>=2:", min_slack_r2,
      "; least positive-degree bracket (value,n,r):", min_bracket)

def conv(A, B, t):
    return sum(A[i]*B[t-i] for i in range(max(0,t-len(B)+1), min(t,len(A)-1)+1))

def D(m, n, t):
    return conv(R[m-1], R[n+1], t) - conv(R[m], R[n], t)

zeros = positives = 0
for n in range(1, N):
    for m in range(1, n+1):
        for t in range((m-1)//2+1):
            d = D(m, n, t)
            if d < 0:
                raise AssertionError(("original negative coefficient", m, n, m+n-t, d))
            rhs = 0
            if t >= 1:
                rhs = (n-m+1)*sum(R[m-1][i]*(2*R[n][t-1-i] -
                    ((n+m-1)*R[n-1][t-2-i] if i <= t-2 else 0)) for i in range(t))
            if t >= 2:
                rhs += (m-1)**2 * D(m-1, n-1, t-2)
            assert d == rhs and (d == 0) == (t == 0), ("induction", m, n, t, d, rhs)
            zeros += d == 0
            positives += d > 0
print("Original stable-cone differences and recurrence through n=49:", zeros, "zeros,", positives, "positive")

# Independent large-index RSK check: append a long first row to each lower
# partition. The dimension is evaluated by the hook-length formula.
m = n = 257
T = 32
large = {s: [] for s in (256, 257, 258)}
layer = {(): 1}
for r in range(T+1):
    for s, row in large.items():
        k = s-r
        total = 0
        for mu, f in layer.items():
            a = comb(s, r)*f*prod(k+i-v for i, v in enumerate(mu, 1))
            b = prod(k+i for i in range(1, len(mu)+1))
            dim, rem = divmod(a, b)
            assert not rem
            total += dim*dim
        assert total == F(s, r), ("large stable formula", s, r)
        row.append(total)
    if r < T:
        layer = next_layer(layer)
for t in (17, 32):
    left = conv(large[256], large[258], t)
    right = conv(large[257], large[257], t)
    print("Exact (m,n,degree,left,right,difference):", (m, n, m+n-t, left, right, left-right))
```
