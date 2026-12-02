```python
from itertools import accumulate
from math import comb, isqrt

N = 512
v = {m: {1: (1,) * m} for m in range(1, 5)}
for m in v:
    for n in range(1, N):
        v[m][n + 1] = tuple(accumulate(v[m][n]))[::-1]

def omega(n, m):
    return sum(v[m][n])

def gamma(n):
    g = []
    for i in range(min(3, (n - 2) // 2) + 1):
        h = sum((-1)**l * comb(n + 1, l) * omega(n, i + 1 - l)
                for l in range(i + 1))
        g.append(h - sum(comb(n - 2 - 2*j, i - j) * a
                         for j, a in enumerate(g)))
    return g

def ceil_cuberoot(x):
    lo, hi = 0, 1 << ((x.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 < x:
            lo = mid
        else:
            hi = mid
    return hi

def L(n):
    return omega(n, 3) - (2*n - 3) * omega(n, 2)

def slack_bits(capacity, used):
    d = capacity.bit_length() - used.bit_length()
    return d - int((used << d) > capacity)

for n in range(6, N + 1):
    g = gamma(n)
    V, B = g[1:3]
    assert V == omega(n, 2) - 2*n + 1
    assert B == L(n) + 2*n*n - 6*n + 1
    edge_cap = V*V // 4
    assert 0 < B <= edge_cap
    if n >= 8:
        T = g[3]
        q = isqrt(B // 3)
        assert 3*q <= V and 3*q*q <= B and 0 < T <= q**3
        if n in (8, 10, 14):
            print("n, gamma through triangles, bipartite edge cap, tripartite q, q^3:",
                  n, g, edge_cap, q, q**3)
        if n in (16, 32, 64, 128, 256, 512):
            print("n, floor(log2(edge_cap/B)), floor(log2(q^3/T)):",
                  n, slack_bits(edge_cap, B), slack_bits(q**3, T))
print("Verified exact edge witnesses for n=6..512 and triangle witnesses for n=8..512")

# Each componentwise inequality persists after any number of transfer steps,
# since every entry of the transfer matrix is nonnegative.
def check_step(m, n, k, a, b):
    old, new = v[m][n], v[m][n+k]
    diff = tuple(a*y - b*x for x, y in zip(old, new))
    assert min(diff) >= 0
    print(f"{a} v_{n+k}({m}) - {b} v_{n}({m}) =", diff)

check_step(2, 2, 2, 2, 5)       # Omega_{n+2}(2) >= (5/2) Omega_n(2)
check_step(3, 1, 2, -1, -6)     # Omega_{n+2}(3) <= 6 Omega_n(3)
check_step(3, 2, 3, 1, 10)      # Omega_{n+3}(3) >= 10 Omega_n(3)
check_step(2, 1, 3, -1, -5)     # Omega_{n+3}(2) <= 5 Omega_n(2)
check_step(4, 3, 3, -1, -27)    # Omega_{n+3}(4) <= 27 Omega_n(4)

# V_{n+2} >= (5/2)V_n for n>=2, so V^2 grows faster than Omega(3).
for n in (11, 12):
    V = gamma(n)[1]
    margin = V*V - 4*omega(n, 3)
    assert margin >= 0
    print("edge induction seed (n,V,Omega(3),V^2-4Omega(3)):",
          n, V, omega(n, 3), margin)

# L(n+3) >= 10 L(n) for n>=5: the leftover binary coefficient is
# 10(2n-3)-5(2n+3) = 10n-45. A tripartite witness q can thus triple
# every three steps, since its edge cost grows by 9 and its capacity by 27.
def triangle_seed(n):
    q = ceil_cuberoot(omega(n, 4))
    return q, L(n) - 3*q*q, q**3 - omega(n, 4)

start = next(n for n in range(8, 50)
             if all(triangle_seed(k)[1] >= 0 for k in range(n, n+3)))
for n in range(start, start + 3):
    q, edge_margin, triangle_margin = triangle_seed(n)
    print("triangle induction seed (n,L,Omega(4),q,L-3q^2,q^3-Omega(4)):",
          n, L(n), omega(n, 4), q, edge_margin, triangle_margin)
```
