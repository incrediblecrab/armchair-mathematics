```python
from fractions import Fraction as F
from math import prod

N = 36
target = F(89, 325)
irr = {}
layers = [{} for _ in range(N + 1)]
layers[0][1] = (F(1), F(1))
cap = (1 << (N // 2 + 1)) - 1

for j in range(1, N + 1):
    # Subtract roots in proper subfields, transporting their norms to degree j.
    roots = [(4**j - 1) // 3] * 3
    for e, counts in irr.items():
        if j % e == 0:
            for h, count in enumerate(counts):
                roots[(j // e * h) % 3] -= e * count
    assert all(v >= 0 and v % j == 0 for v in roots) and roots[1] == roots[2]
    irr[j] = [v // j for v in roots]
    a, b, _ = irr[j]

    # Degree-j mass by total multiplicity, at the trivial and a nontrivial
    # determinant character. Use the logarithmic derivative of the product
    # over irreducibles f and i>=1 of (1-chi(norm(f))*t/4**(j*i))**(-1).
    R = N // j
    weights = []
    for twisted in (False, True):
        L = [F(0)] + [F(a - b if twisted and s % 3 else a + 2*b,
                          4**(j*s) - 1) for s in range(1, R + 1)]
        w = [F(1)]
        for r in range(1, R + 1):
            w.append(sum(L[s] * w[r-s] for s in range(1, r + 1)) / r)
        weights.append(w)

    for d in range(N - j, -1, -1):
        for mask, (p, t) in layers[d].items():
            reach = mask
            for r in range(1, (N - d)//j + 1):
                reach = (reach | (reach << j)) & cap
                dest = layers[d + j*r]
                u, v = dest.get(reach, (0, 0))
                dest[reach] = u + p*weights[0][r], v + t*weights[1][r]

assert irr[6][0] == 222 and sum(irr[5]) == 204
def delta(n, k):
    return sum(p + 2*t for mask, (p,t) in layers[n].items() if not (mask >> k) & 1)

for n in range(1, N + 1):
    assert sum(p for p,t in layers[n].values()) == 1
    assert sum(t for p,t in layers[n].values()) == 0
assert delta(3, 1) == F(2, 7)
assert min(delta(6, k) for k in (2, 3)) >= F(222, 1365) + F(204, 1023)

best = None
for n in range(9, N + 1, 3):
    order = 4**(n*(n-1)//2) * prod(4**i-1 for i in range(1,n+1)) // 9
    row = [(delta(n, k), k) for k in range(2, n//2 + 1)]
    for x, k in row:
        assert (order*x).denominator == 1
        if n == 9 or x < target:
            print("n,k,delta,PSL_derangements:", n, k, x, order*x)
        if best is None or x < best[0]:
            best = (x, n, k)
    x, k = min(row)
    print("n, minimizing k, floor(10^6 * min), floor(10^6 * max):",
          n, k, (10**6*x)//1, (10**6*max(row)[0])//1)
print("global minimum (delta,n,k):", str(best[0]), best[1], best[2])
print("exact minimum minus target:", best[0] - target)
```
