```python
from collections import Counter
from math import comb, factorial
import numpy as np
from sympy import nextprime

N, K = 260, 27
H = N + K - 1
fac = [factorial(s) for s in range(N + 1)]
U = [[0] * (N + 1) for _ in range(K + 1)]
U[0][0] = 1

# Let F_a(t) be Gessel's determinant with t=z^2. In two variables
# t=uv its matrix is (d_u^i d_v^j F_1(uv))_{0<=i,j<a}: mixed
# derivatives cancel in pairs, and the remaining row/column factors cancel
# in the determinant. Desnanot-Jacobi on the bordered derivative matrix gives
# F_{a-1} F_{a+1} = F_a (F_a' + t F_a'') - t (F_a')^2.
# Each step consumes one coefficient of precision; all F_a(0)=1.
modulus, p, primes = 1, 2**26, []
while modulus <= fac[N]:
    p = int(nextprime(p))
    primes.append(p)
    assert p > H and (H + 1) * (p - 1)**2 < 2**63 - 1
    crt_inv = pow(modulus % p, -1, p)
    f = [1] * (H + 1)
    for s in range(1, H + 1):
        f[s] = f[s-1] * s % p
    ifac = [1] * (H + 1)
    ifac[H] = pow(f[H], -1, p)
    for s in range(H, 0, -1):
        ifac[s-1] = ifac[s] * s % p
    fsq = np.array([v*v % p for v in f[:N+1]], dtype=np.int64)
    cur = np.array([v*v % p for v in ifac], dtype=np.int64)
    prev = np.zeros_like(cur)
    prev[0] = 1

    for a in range(1, K + 1):
        residues = (cur[:N+1] * fsq % p).tolist()
        col = U[a]
        for s, r in enumerate(residues):
            v = col[s]
            col[s] = v + modulus * (((r - v % p) * crt_inv) % p)
        if a == K:
            break

        h = len(cur) - 1
        j = np.arange(1, h + 1, dtype=np.int64)
        deriv = j * cur[1:] % p
        radial = j * deriv % p
        num = np.convolve(cur, radial)[:h] % p
        num[1:] -= np.convolve(deriv, deriv)[:h-1] % p
        nxt = np.empty(h, dtype=np.int64)
        nxt[0] = num[0] % p
        for s in range(1, h):
            nxt[s] = (num[s] - np.dot(prev[1:s+1], nxt[:s][::-1])) % p
        assert nxt[0] == 1
        prev, cur = cur, nxt
    modulus *= p

P = [[0] + [U[a][s] - U[a-1][s] for a in range(1, K+1)]
     for s in range(N+1)]
for s in range(1, N+1):
    assert U[1][s] == 1 and U[2][s] == comb(2*s, s)//(s+1)
    assert all(v >= 0 for v in P[s]) and U[K][s] <= fac[s]
    if s <= K:
        assert U[s][s] == fac[s] and P[s][s] == 1
assert P[10][1:11] == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
print("CRT:", len(primes), "consecutive primes", primes[0], primes[-1],
      "product bits", modulus.bit_length(), "260! bits", fac[N].bit_length())

def coeff(i, j, d):
    return sum(P[i][a] * P[j][d-a] for a in range(1, d))

def cmp(x, y):
    z = x[0]*y[1] - y[0]*x[1]
    return (z > 0) - (z < 0)

def keep_min(old, ratio, loc):
    return (ratio, loc) if old is None or cmp(ratio, old[0]) < 0 else old

scale = 10**12
def floor12(r):
    return scale*r[0]//r[1]

signs = [Counter() for _ in range(3)]
orders, diag_orders = Counter(), Counter()
odd_min = all_min = smallest_D = candidate = None
print("order key = (sign(odd-left), sign(odd-right)); floors in units of 10^-12")
for k in range(7, 14):
    local_orders = Counter()
    local_min = None
    for m in range(k*k, 3*k*k//2 + 1):
        for n in range(m, m + k//2 + 1):
            ratios = []
            for t, d in enumerate(range(2*k, 2*k+3)):
                L = coeff(m-1, n+1, d)
                R = coeff(m, n, d)
                D = L - R
                assert R > 0
                ratio, loc = (D, R), (k, m, n, d)
                ratios.append(ratio)
                signs[t][(D > 0) - (D < 0)] += 1
                all_min = keep_min(all_min, ratio, loc)
                if smallest_D is None or D < smallest_D[0]:
                    smallest_D = (D, loc)
                if D < 0 and candidate is None:
                    candidate = (m, n, d, L, R)
            key = (cmp(ratios[1], ratios[0]), cmp(ratios[1], ratios[2]))
            local_orders[key] += 1
            orders[key] += 1
            if m == n:
                diag_orders[key] += 1
            loc = (k, m, n, 2*k+1)
            local_min = keep_min(local_min, ratios[1], loc)
            odd_min = keep_min(odd_min, ratios[1], loc)
    print("k", k, "triples", sum(local_orders.values()), "orders", dict(local_orders),
          "min odd at", local_min[1], "floor", floor12(local_min[0]))

print("D sign counts (left, odd, right):", [dict(c) for c in signs])
print("orders:", dict(orders), "diagonal only:", dict(diag_orders))
for label, (r, loc) in [("all", all_min), ("odd", odd_min)]:
    k, m, n, d = loc
    triple = []
    for deg in range(2*k, 2*k+3):
        R = coeff(m, n, deg)
        triple.append(floor12((coeff(m-1, n+1, deg)-R, R)))
    print("minimum", label, "at", loc, "three floors", triple)
print("smallest absolute-scale D and location:", smallest_D)
print("counterexample (m,n,d,L,R):", candidate)
```
