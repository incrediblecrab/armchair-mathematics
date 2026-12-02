```python
from collections import defaultdict, deque
from itertools import permutations
from math import comb, factorial, prod
import sympy as sp

shapes = {(): 1}
P = [[1]]
for s in range(1, 11):
    children = defaultdict(int)
    for shape, count in shapes.items():
        for i in range(len(shape) + 1):
            width = shape[i] if i < len(shape) else 0
            if i == 0 or shape[i - 1] > width:
                children[shape[:i] + (width + 1,) + shape[i + 1:]] += count
    shapes = children
    row = [0] * (s + 1)
    for shape, count in shapes.items():
        row[shape[0]] += count**2
    assert sum(row) == factorial(s)
    P.append(row)

cases = defaultdict(list)
limits = defaultdict(int)
for m in range(3, 11):
    a, b = P[m - 1] + [0], P[m]
    N = m
    for k in range(1, m + 1):
        A, C, B = a[k], a[k - 1], b[k]
        for slope, constant in ((A, C - B), (C, A - B)):
            if slope:
                N = max(N, -(constant // slope))
            else:
                assert constant >= 0
    for n in range(261, N):
        degrees = set()
        for k in range(1, m + 1):
            A, C, B = a[k], a[k - 1], b[k]
            if n * A + C < B:
                degrees.update(range(k + 1, k + n + 1))
            elif A + n * C < B:
                assert A > C
                last = min(n, (B - 1 - (n + 1) * C) // (A - C))
                degrees.update(range(k + 1, k + last + 1))
        for d in sorted(degrees):
            cases[m, d].append(n)
            for h in range(1, d):
                limits[h] = max(limits[h], n + 1)
print("Maximum long-row index needed by LIS bound:", dict(sorted(limits.items())))

# U[h][s] = number of permutations of size s with LIS <= h.
U = {0: [1] + [0] * max(limits.values()), 1: [1] * (limits[1] + 1)}
U[2] = [1]
for s in range(limits[2]):
    U[2].append(U[2][-1] * (4*s + 2) // (s + 2))

def gessel_column(h, last):
    # Express det(I_|i-j|(2z)) as sum c*z^-r*I0^(h-j)*I1^j.
    # All summands have Bessel degree h, so temporarily set I0=1.
    q, b = sp.symbols("q b")
    I = [1, b]
    for j in range(1, h - 1):
        I.append(I[j - 1] - j*q*I[j])
    det = 0
    for perm in permutations(range(h)):
        inversions = sum(perm[i] > perm[j]
                         for i in range(h) for j in range(i + 1, h))
        det += (-1)**inversions * prod(I[abs(i - perm[i])] for i in range(h))
    terms = [(r, j, int(c)) for (r, j), c in sp.Poly(det, q, b).terms()]
    R = max(r for r, j, c in terms)
    print("Gessel determinant", h, "(r,j,c):", terms)

    # t[p,j] = p! [z^p] I0^(h-j)*I1^j.
    # I0'=2I1 and I1'=2I0-I1/z give the integer recurrence below.
    t = [1] + [0]*h
    buf = deque(maxlen=R + 1)
    central = 1
    out = []
    for p in range(2*last + R + 1):
        if p:
            padded = [0] + t + [0]
            t = [2*p*((h-j)*padded[j+2] + j*padded[j]) // (p+j)
                 for j in range(h + 1)]
        buf.append(t)
        if p < R or (p - R) % 2:
            continue
        s = (p - R) // 2
        if s:
            central = central * (4*s - 2) // s
        # Apply Gessel's (s!)^2 factor with common denominator (2s+R)!.
        mul = [1] * (R + 1)
        for r in range(R - 1, -1, -1):
            mul[r] = (2*s + r + 1) * mul[r+1]
        num = sum(c * buf[r][j] * mul[r] for r, j, c in terms)
        val, rem = divmod(num, central * mul[0])
        assert rem == 0 and val > 0, (h, s)
        out.append(val)
    return out

for h in sorted(limits):
    if h >= 3:
        U[h] = gessel_column(h, limits[h])
    for s in range(1, 11):
        assert U[h][s] == sum(P[s][:h+1])

def long(s, ell):
    return U[ell][s] - U[ell - 1][s]

def coefficient(m, n, d):
    return sum(P[m][k] * long(n, d-k) for k in range(1, min(m, d-1) + 1))

total = 0
for (m, d), ns in sorted(cases.items()):
    min_floor = None
    for n in ns:
        left = coefficient(m-1, n+1, d)
        right = coefficient(m, n, d)
        D = left - right
        if D < 0:
            print("COUNTEREXAMPLE (m,n,d,left,right,D):", m, n, d, left, right, D)
            raise SystemExit
        assert D > 0, ("tie", m, n, d)
        scale = long(n, d-1)
        assert scale > 0
        ratio_floor = D // scale
        if min_floor is None or ratio_floor < min_floor:
            min_floor, argmin = ratio_floor, n
    total += len(ns)
    print(f"m={m}, d={d}, n={ns[0]}..{ns[-1]}, positive={len(ns)}, "
          f"min floor(D/P[n,d-1])={min_floor}, first attained at n={argmin}")
print("Total exact unscreened coefficients checked:", total)
```
