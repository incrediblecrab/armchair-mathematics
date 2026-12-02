```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial

R = 32
rs = range(4, R + 1)
band = {r: [0] for r in rs}
cap = {r: [0] for r in rs}

for t in range(1, 3 * R + 8):
    # First-row expansion of the uncapped Hessenberg determinant.
    det = [1]
    h = [0] + [(-t - 1)**(k - 1) * comb(t + k + 1, 2 * k + 1)
               for k in range(1, R + 1)]
    for r in range(1, R + 1):
        det.append(sum(h[k] * det[r-k] for k in range(1, r + 1)))

    W = [[0] * (t + 1) for _ in range(t + 1)]
    for y in range(1, t + 1):
        tail = 0
        for z in range(t, y - 1, -1):
            tail += (z - y + 1) * (t - z + 1)
            W[y][z] = y * tail

    # F_r(a,b) = f[b] for every 1 <= a <= b.
    f = [0] + list(range(t, 0, -1))
    for r in range(1, R + 1):
        B = sum(b * f[b] for b in range(1, t + 1))
        assert B == det[r], (r, t, B, det[r])
        g = [0] * (t + 1)
        diag = C = 0
        for y in range(1, t + 1):
            diag += y * f[y]
            s = diag  # S_r(y,y)
            g[y] = s
            C += s * W[y][y]
            for z in range(y + 1, t + 1):
                s += y * f[z]  # S_r(y,z)
                g[y] += s
                C += s * W[y][z]
        if r in cap:
            band[r].append(B)
            cap[r].append(C)
        f = g

# Independent check of the cap and overlap: form the actual shifted rows
# and compare every pair of labels occupying a shared column.
def direct(r, t):
    lam = list(range(2*r + 3, 2, -2)) + [2, 1]
    mu = list(range(2*r, 0, -2)) + [0, 0, 0]
    prev_start, prev = 0, {(): 1}
    for i, (l, m) in enumerate(zip(lam, mu), 1):
        start = i + m
        end = start + l - m
        overlap = range(max(start, prev_start),
                        min(end, prev_start + len(next(iter(prev)))))
        cur = {}
        for v in combinations_with_replacement(range(1, t + 1), l - m):
            cur[v] = sum(count for u, count in prev.items()
                         if all(u[j - prev_start] <= v[j - start] for j in overlap))
        prev_start, prev = start, cur
    return sum(prev.values())

for r in rs:
    for t in (1, 2, 3):
        assert direct(r, t) == cap[r][t], (r, t)

def scaled_coefficients(values, n):
    # n! times the monomial coefficients, using Newton forward differences.
    diff = values[:n+1]
    basis = [1]
    result = [0] * (n + 1)
    den = factorial(n)
    for k in range(n + 1):
        w = diff[0] * (den // factorial(k))
        for j, v in enumerate(basis):
            result[j] += w * v
        basis = [a - k*b for a, b in zip([0] + basis, basis + [0])]
        diff = [b-a for a, b in zip(diff, diff[1:])]
    assert result[0] == 0 and result[-1] > 0 and sum(result) == den
    check = 0
    for v in reversed(result):
        check = check * (n + 1) + v
    assert check == den * values[n+1]
    return result

controls = {}
for r in rs:
    n = 3*r
    controls[r] = Fraction(scaled_coefficients(band[r], n)[1], factorial(n))
    assert controls[r] == Fraction(factorial(r+1)*factorial(r-1), factorial(2*r+1))
print("Uncapped determinant and linear controls all match.")

linear = []
positive = zero = negative = 0
first = None
for r in rs:
    n = 3*r + 6
    a = scaled_coefficients(cap[r], n)
    c1 = Fraction(a[1], factorial(n))
    linear.append(c1)
    neg = [j for j in range(1, n + 1) if a[j] < 0]
    positive += sum(v > 0 for v in a[1:])
    zero += sum(v == 0 for v in a[1:])
    negative += len(neg)
    print("r", r, "linear", c1, "capped/uncapped", c1 / controls[r],
          "negative degrees", neg)
    if neg and first is None:
        first = r
        print("Witness lambda:", list(range(2*r+3, 2, -2)) + [2, 1])
        print("Witness mu:", list(range(2*r, 0, -2)))
        print("Exact negative coefficients:", [(j, str(Fraction(a[j], factorial(n)))) for j in neg])
        print("Witness counts t=0..n:", cap[r][:n+1])
print("Nonconstant coefficients (+,0,-):", positive, zero, negative)
print("Linear coefficients strictly decreasing:", all(a > b for a, b in zip(linear, linear[1:])))
print("r=4 counts t=0..18:", cap[4][:19])
```
