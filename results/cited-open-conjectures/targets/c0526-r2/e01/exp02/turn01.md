```python
from fractions import Fraction as F
from itertools import accumulate
from math import comb, factorial
from sympy import integer_nthroot

N = 256
R = (N - 2) // 2
C = [[comb(n, j) for j in range(n + 1)] for n in range(N + 2)]

# (6.5): count fence words by their last gap, then sum over that gap.
omega = [[0] * (R + 2) for _ in range(N + 1)]
for M in range(1, R + 2):
    ends = [1] * M
    for n in range(1, N + 1):
        omega[n][M] = sum(ends)
        if n < N:
            ends = list(accumulate(ends))[::-1]

def gamma(n):
    d = n - 2
    g = []
    for j in range(d // 2 + 1):
        h = sum((-1)**i * C[n+1][i] * omega[n][j+1-i]
                for i in range(j+1))
        g.append(h - sum(C[d-2*i][j-i] * g[i] for i in range(j)))
    return g

# Exact minimum (r-1)-shadow of m r-faces with r colors.
# For k colors, k*q+b vertices give q^(k-b)*(q+1)^b top cliques.
def top_shadow(m, r):
    shadow = 0
    for k in range(r, 0, -1):
        if not m:
            break
        q = int(integer_nthroot(m, k)[0])
        lo, hi = 0, k
        while hi - lo > 1:
            b = (hi + lo) // 2
            if q**(k-b) * (q+1)**b <= m:
                lo = b
            else:
                hi = b
        b = lo
        p = q**(k-b) * (q+1)**b
        shadow += (k-b) * (p // q) + b * (p // (q+1))
        m -= p
    assert m == 0
    return shadow

# Independent parity formula: Euler numbers from 2A'=1+A^2, A=sec+tan.
E = [1, 1]
for n in range(1, N + 1):
    twice = sum(C[n][k] * E[k] * E[n-k] for k in range(n+1))
    assert twice % 2 == 0
    E.append(twice // 2)

tau = [F((-1)**j, factorial(2*j+1)) for j in range(N//2+1)]
eta = [F(0)]
for j in range(1, len(tau)):
    eta.append(-tau[j] - sum((i*eta[i]*tau[j-i] for i in range(1,j)), F(0))/j)

def kernel_top(n):
    a = [F(0)] + [j*eta[j]*(n+3-2**(2*j+1)) for j in range(1,n//2+1)]
    c = [F(1)]
    for i in range(1, n//2+1):
        c.append(sum(a[j]*c[i-j] for j in range(1,i+1))/i)
    odd = n % 2
    return sum((-1)**i * c[i] * F(E[l]*E[l+odd], (1+odd)*factorial(l))
               for i in range(len(c)) for l in [n-2*i])

cross = set(range(4, 33)) | {63,64,127,128,255,256}
sample = {6,7,10,11,12,31,32,63,64,127,128,255,256}
worst = {}
first_bound_failure = {}
simple_fail = []
print("n r floor(z_r) floor(10000*n*(1-top/leading_Euler_term))")
for n in range(4, N+1):
    g = gamma(n)
    r, m = len(g)-1, g[-1]
    if n in cross:
        other = kernel_top(n)
        assert other == m, (n, m, other)
    if n >= 11:
        for label, passes in [
            ("top > n!*(2/5)^n/14", 14*5**n*m > factorial(n)*2**n),
            ("n!*(2/5)^n/14 > ((r+1)/2)^r",
             factorial(n)*2**(n+r) > 14*5**n*(r+1)**r)
        ]:
            if not passes:
                first_bound_failure.setdefault(label, n)
    q, exact = integer_nthroot(m, r)
    if n in sample:
        odd = n % 2
        lead = F(E[n]*E[n+odd], (1+odd)*factorial(n))
        print(n, r, int(q), (10000*n*(1-m/lead))//1)
    if r < 2:
        continue
    sh = top_shadow(m, r)
    if sh > g[-2]:
        print("COUNTEREXAMPLE:", "n =", n, "gamma =", g,
              "required shadow =", sh, "available =", g[-2])
        break
    ratio = F(g[-2], sh)
    if n % 2 not in worst or ratio < worst[n%2][0]:
        worst[n%2] = (ratio, n, m, sh, g[-2])
    if r*(int(q) + int(not exact))**(r-1) > g[-2]:
        simple_fail.append(n)
    if n <= 12:
        print("certificate (n, top, min_shadow, available):", n, m, sh, g[-2])
else:
    print("All top FFK transitions pass for 6 <= n <=", N)
    print("Tightest available/min_shadow by parity (ratio,n,top,shadow,available):", worst)
    print("Sizes where equal-part certificate alone did not suffice:", simple_fail)
    print("First failures of proposed lower-bound comparisons:", first_bound_failure)
    print("Independent exact parity-formula matches:", len(cross), "sizes")
```
