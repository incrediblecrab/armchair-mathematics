```python
from math import factorial
from decimal import Decimal, localcontext
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which

m = 32
n, k = m*m, 3*m
fac = [factorial(i) for i in range(n + 1)]

# (3.16): r! (U_r - U_{r-1}) is the r-th forward difference
# of j -> C_j(n)^2 at zero, since (1-v) sum U_r v^r = e^-v sum A_j v^j.
c = [1, n - 1]
for j in range(2, n + 1):
    c.append((n - j)*c[-1] - (j - 1)*c[-2])
diff = [x*x for x in c]
upper = [0]*(n + 1)
u = 0
for r in range(n):
    v, rem = divmod(diff[0], fac[r])
    assert rem == 0
    u += v
    upper[n-r] = u
    diff = [y-x for x, y in zip(diff, diff[1:])]

# Bound U_{n-a}-P[n,a] by the two-row hook majorant in Lemma 3.8.
# After the first two rows reach a+1, each further increment reduces
# the majorant by a factor at most (n-2a-2)/(a+2)^2.
lower = upper.copy()
for a in range(1, n + 1):
    s = n - 2*a - 2
    if s < 0:
        continue
    h = (a+2)**2
    if s >= h:
        lower[a] = 0
    else:
        err = fac[n]**2*h**2 // (fac[a+1]**4*fac[s]*(h-s)**2)
        lower[a] = max(0, upper[a] - err)

# Find the minimum over centers for which the triple is already exact.
best = n-1
for a in range(2, n):
    if any(lower[j] != upper[j] for j in (a-1, a, a+1)):
        continue
    if upper[a]**2 * upper[best-1]*upper[best+1] < upper[best]**2 * upper[a-1]*upper[a+1]:
        best = a
bn, bd = upper[best]**2, upper[best-1]*upper[best+1]
unresolved = [a for a in range(2, n) if a != best and
              lower[a]**2*bd <= bn*upper[a-1]*upper[a+1]]
print("n, exact-tail minimizer, floor(10^18 R_min_tail):", n, best, 10**18*bn//bd)
print("indices not yet excluded from beating or tying it:", unresolved)
ln, ld = lower[k]**2, upper[k-1]*upper[k+1]
hn, hd = upper[k]**2, lower[k-1]*lower[k+1]
if hd:
    print("target lower and upper floors for 10^18 R:",
          10**18*ln//ld, 10**18*hn//hd)
    print("target exact lower bound on D is positive:", ln-ld > 0)
    with localcontext() as ctx:
        ctx.prec = 32
        print("mC bracket endpoints (rounded):",
              m*(Decimal(ln)/Decimal(ld)).ln(), m*(Decimal(hn)/Decimal(hd)).ln())
print("native arithmetic for the Toda pass:",
      {x: bool(find_spec(x)) for x in ("flint", "gmpy2", "numba")},
      {x: find_library(x) for x in ("flint", "gmp", "fftw3")},
      "C compiler:", which("cc"))
```
