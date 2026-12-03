```python
from math import comb, factorial
from fractions import Fraction

N, H = 170, 23
B = [[comb(s, i) for i in range(s + 1)] for s in range(N + 1)]
U = [[1] + [0] * N, [1] * (N + 1)]  # U[h][s] = (s!)^2 [z^s] F_h

for h in range(1, H):
    prev, a = U[h - 1], U[h]
    nxt = []
    for s in range(len(a) - 1):
        b = B[s]
        # Pair i and s+1-i in F_h (z F_h')' - z (F_h')^2.
        num = sum((b[i] - (b[i - 1] if i else 0))**2 * a[i] * a[s + 1 - i]
                  for i in range(s // 2 + 1))
        # Divide by F_{h-1}, whose constant coefficient is 1.
        nxt.append(num - sum(b[i]**2 * prev[i] * nxt[s - i]
                             for i in range(1, s + 1)))
    U.append(nxt)

P = [[0] + [U[h][s] - U[h - 1][s] for h in range(1, H + 1)]
     for s in range(146)]
for s in range(1, 146):
    assert U[2][s] == comb(2 * s, s) // (s + 1)
    assert all(v >= 0 for v in P[s])
    if s <= H:
        assert sum(P[s]) == factorial(s)
for a in U[1:]:
    assert all(a[s]**2 <= a[s - 1] * a[s + 1] for s in range(1, 145))

# Independent degree-sensitive check by Young branching and Robinson-Schensted.
shapes = {(): 1}
for s in range(1, 25):
    children = {}
    for shape, dim in shapes.items():
        for i in range(len(shape) + 1):
            if i and i < len(shape) and shape[i - 1] == shape[i]:
                continue
            child = list(shape)
            if i == len(shape):
                child.append(1)
            else:
                child[i] += 1
            key = tuple(child)
            children[key] = children.get(key, 0) + dim
    shapes = children
    row = [0] * (H + 1)
    for shape, dim in shapes.items():
        if shape[0] <= H:
            row[shape[0]] += dim**2
    assert row == P[s]

def coefficient(n, k):
    d = 2 * k
    terms = [P[n - 1][i] * P[n + 1][d - i] - P[n][i] * P[n][d - i]
             for i in range(1, d)]
    return terms[k - 1], sum(terms)

assert coefficient(4, 3) == (-20, 19)
tested = zeros = negatives = tneg = 0
min_D = closest = first_bad = None
for k in range(3, 13):
    compensated = []
    for n in range(18, 145):
        T, D = coefficient(n, k)
        R = D - T
        tested += 1
        zeros += D == 0
        negatives += D < 0
        min_D = min(min_D, (D, n, k)) if min_D is not None else (D, n, k)
        if D < 0 and first_bad is None:
            first_bad = (n, k, T, R, D)
        if T < 0:
            tneg += 1
            ratio = Fraction(R, -T)
            compensated.append((n, ratio))
            rec = (ratio, n, k, T, R, D)
            if closest is None or rec < closest:
                closest = rec
    if compensated:
        nstar, q = min(compensated, key=lambda p: p[1])
        print("k, #T<0, first/last n, min-ratio n, floor(1000*min-ratio):",
              k, len(compensated), compensated[0][0], compensated[-1][0],
              nstar, (1000 * q.numerator) // q.denominator)
    else:
        print("k, #T<0:", k, 0)

print("tested, D>0, D=0, D<0, T<0:", tested, tested - zeros - negatives,
      zeros, negatives, tneg)
print("minimum (D,n,k):", min_D)
if closest:
    q, n, k, T, R, D = closest
    print("minimum R/(-T):", q, "at (n,k,d):", (n, k, 2*k))
    print("T, R, D:", T, R, D)
if first_bad:
    n, k, T, R, D = first_bad
    print("COUNTEREXAMPLE (m,n,d,T,R,D):", (n, n, 2*k, T, R, D))
    for s in (n - 1, n, n + 1):
        print("s, P[s,1:2k]:", s, P[s][1:2*k])
```
