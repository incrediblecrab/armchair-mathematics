```python
from math import factorial, prod

R = 12
one = (1, 0, 0, 0, 0)
orders = range(5, R + 1)
samples = {r: [] for r in orders}

def bareiss_entry(p, u, v, w, denominator):
    # Compute (p*u - v*w)/denominator in Z[b]/(b^5).
    q = []
    for d in range(5):
        t = sum(p[h]*u[d-h] - v[h]*w[d-h] for h in range(d+1))
        t -= sum(denominator[h]*q[d-h] for h in range(1, d+1))
        c, rem = divmod(t, denominator[0])
        assert rem == 0
        q.append(c)
    return tuple(q)

for x in range(1, R*(R-1) + 3):
    moments = [one]
    for n in range(1, 2*R-1):
        v = [x, 0, 0, 0, 0]
        for h in range(1, n):
            for d in range(4, 0, -1):
                v[d] = (x+h)*v[d] + (n-h)*v[d-1]
            v[0] *= x+h
        moments.append(tuple(v))

    A = [[moments[i+j] for j in range(R)] for i in range(R)]
    prev, expected = one, 1
    for k in range(R):
        pivot = A[k][k]  # Leading determinant of order k+1.
        expected *= factorial(k)*prod(range(x, x+k))
        assert pivot[0] == expected
        r = k+1
        if r in samples and x <= r*(r-1)+2:
            samples[r].append(pivot)
        for i in range(k+1, R):
            for j in range(i, R):
                A[i][j] = bareiss_entry(pivot, A[i][j], A[k][i], A[k][j], prev)
        prev = pivot

def interpolate(values):
    # Newton interpolation at 1,2,..., then conversion to ordinary powers.
    diffs = list(values)
    newton = []
    while diffs:
        c, rem = divmod(diffs[0], factorial(len(newton)))
        assert rem == 0
        newton.append(c)
        diffs = [b-a for a, b in zip(diffs, diffs[1:])]
    p = []
    for i in reversed(range(len(newton))):
        q = [newton[i]] + [0]*len(p)
        for k, c in enumerate(p):
            q[k] -= (i+1)*c
            q[k+1] += c
        p = q
    return p

def evaluate(p, x):
    y = 0
    for c in reversed(p):
        y = y*x+c
    return y

totals = [0, 0, 0]
first_negative = None
print("r | (positive, zero, negative) for b^1,...,b^4 | nonzero x-degree ranges")
for r in orders:
    S = r*(r-1)
    counts, supports = [], []
    for j in range(1, 5):
        ys = [v[j] for v in samples[r]]
        assert len(ys) == S+2
        p = interpolate(ys[:-1])
        assert all(evaluate(p, x) == y for x, y in enumerate(ys, 1))  # Includes held-out S+2.
        assert not any(p[S-j+1:])
        p = p[:S-j+1]
        pos, zero, neg = (sum(c > 0 for c in p), p.count(0), sum(c < 0 for c in p))
        counts.append((pos, zero, neg))
        totals = [a+b for a, b in zip(totals, counts[-1])]
        nz = [k for k, c in enumerate(p) if c]
        supports.append((nz[0], nz[-1]) if nz else None)
        if neg and first_negative is None:
            k = next(k for k, c in enumerate(p) if c < 0)
            first_negative = (r, k, S-k-j, j, p[k])
        if r == 5 and j == 4:
            print("r=5, [b^4] at a=1, nonzero (x exponent, coefficient):",
                  [(k, p[k]) for k in nz])
    print(r, counts, supports)
print("Totals (positive, zero, negative):", tuple(totals))
print("First negative (r, x exponent, a exponent, b exponent, coefficient):", first_negative)
```
