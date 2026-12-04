```python
import numpy as np
import mpmath as mp
from itertools import count

mp.mp.dps = 60
mp.iv.dps = 45
lam = mp.pi / mp.sqrt(6)

def cutoff(m, y):
    t = int((lam * m / mp.lambertw(mp.mpf(m) / y))**2)
    def f(k):
        s = mp.iv.sqrt(6 * k) / mp.iv.pi
        return s * mp.iv.exp(-m / s)
    assert f(t) < y and f(t + 1) > y
    assert 6*m + 2 <= t <= (5*m*m - 5*m + 4)//2
    return t

def partition_d(T):
    shifts = []
    for j in count(1):
        g = j*(3*j-1)//2
        if g > T:
            break
        shifts.append((g, g+j, j % 2))
    p = [1] + [0]*T
    for k in range(1, T+1):
        z = 0
        for g, h, positive in shifts:
            if g > k:
                break
            v = p[k-g]
            if h <= k:
                v += p[k-h]
            z = z + v if positive else z - v
        p[k] = z
    d = np.array([1, p[1]-2] +
                 [p[k]-2*p[k-1]+p[k-2] for k in range(2, T+1)], dtype=object)
    assert d[1] == -1 and min(d[2:]) >= 0
    return d

def divide_minus(f, j):
    # Each residue class takes a prefix sum: divide by 1-q^j.
    N = len(f)
    if j >= N:
        return
    h = N - N % j
    rows = f[:h].reshape(-1, j)
    np.cumsum(rows, axis=0, out=rows)
    if h < N:
        f[h:] += f[h-j:h-j+N-h]

def subset_counts(m, T):
    plus = np.zeros(T+1, dtype=object)
    minus = plus.copy()
    parts = plus.copy()
    plus[0] = minus[0] = parts[0] = 1

    # r distinct labels >m have series q^(rm+r(r+1)/2)/(q;q)_r.
    for r in count(1):
        h = r*m + r*(r+1)//2
        if h > T:
            break
        parts = parts[:T+1-h]
        divide_minus(parts, r)
        plus[h:] += parts
        if r % 2:
            minus[h:] -= parts
        else:
            minus[h:] += parts
    del parts

    for j in (2*m-1, 3*m-1):
        divide_minus(minus, j)
        plus[j:] -= plus[:-j]
        divide_minus(plus, 2*j)  # 1/(1+q^j)=(1-q^j)/(1-q^(2j))
    for j in range(5*m+1, min(6*m, T)+1):
        plus[j:] += plus[:-j]
        minus[j:] -= minus[:-j]

    diff = plus - minus
    assert all(v % 2 == 0 for v in diff)
    odd = diff // 2
    even = plus - odd
    assert min(even) >= 0 and min(odd) >= 0
    return even, odd

def paper_coefficients(m, T):
    c = np.zeros(T+1, dtype=object)
    c[0:3] = [1, -2, 1]
    for i in range(1, m+1):
        j = 5*m+i
        c[j:] -= c[:-j]
        divide_minus(c, i)
    for j in (2*m-1, 3*m-1):
        divide_minus(c, j)
    return c

grid = {
    n: [(y, cutoff(5*n, y)) for y in ys]
    for n, ys in [(61, (1, 4, 16, 64, 128)),
                  (90, (1, 4, 16, 64)),
                  (122, (1, 4, 16, 64))]
}
d = partition_d(max(t for row in grid.values() for _, t in row))
dpos = d.copy()
dpos[1] = 0
best = None
negative = 0
print("n y t sign (A-B)/A A/(d*cosh(y)) B/(d*sinh(y)) (A-B)/(d*exp(-y))", flush=True)
for n, row in grid.items():
    m = 5*n
    T = max(t for _, t in row)
    even, odd = subset_counts(m, T)
    direct = paper_coefficients(m, T) if n == 61 else None
    for y, t in row:
        # At residual degree 1, an odd subset contributes +1, an even subset -1.
        A = int(np.dot(even[:t+1], dpos[t::-1])) + odd[t-1]
        B = int(np.dot(odd[:t+1], dpos[t::-1])) + even[t-1]
        C = A-B
        if direct is not None:
            assert C == direct[t]
        if C < 0:
            assert C == paper_coefficients(m, t)[t]
            print("COUNTEREXAMPLE n,k,A,B,coefficient:", n, t, A, B, C, flush=True)
            negative += 1
        ratios = (mp.mpf(C)/A, A/(d[t]*mp.cosh(y)), B/(d[t]*mp.sinh(y)),
                  C/(d[t]*mp.exp(-y)))
        print(n, y, t, (C > 0)-(C < 0), *(mp.nstr(x, 9) for x in ratios), flush=True)
        if best is None or B*best[3] > best[4]*A:
            best = (n, y, t, A, B, C, d[t])
    del even, odd, direct
print("negative_count =", negative)
for label, value in zip(("n", "y", "t", "A", "B", "A-B", "d(t)"), best):
    print("closest", label, "=", value)
```
