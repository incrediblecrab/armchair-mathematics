```python
from math import comb, factorial, log
from time import monotonic
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which

print("arithmetic backends:", {s: bool(find_spec(s)) for s in ("flint", "gmpy2")},
      "libraries:", {s: find_library(s) for s in ("flint", "gmp")},
      "compiler:", which("c++"), flush=True)
try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

# All requested counts are coefficients of the paper's Gessel determinants.
# Work with u_h(d)=(d!)^2 [x^d] D_h, so no modular sign inference is needed.
ns = (96, 144, 192, 288, 384, 408, 432)
slopes = ((1,24), (1,16), (1,12), (1,8), (1,6), (1,4), (1,3), (2,5), (1,2))
targets = [(n, a, b, n*a//b) for n in ns for a,b in slopes
           if n*a % b == 0 and n*a//b <= 72]
J = 9
H = max(k+J+1 for n,a,b,k in targets)
top = max(n+k+J+1 for n,a,b,k in targets)
need = {n: {h for nn,a,b,k in targets if nn == n
            for h in range(max(1,k-J-1),k+J+2)} for n in ns}
P = {n: {} for n in ns}
fac = [Z(factorial(i)) for i in range(top+1)]
sq, delta = [], []
for d in range(top+1):
    c = [Z(comb(d,i)) for i in range(d+1)]
    sq.append([v*v for v in c])
    delta.append([(c[i]-(c[i-1] if i else 0))**2 for i in range(d//2+1)])

old = [Z(1)] + [Z(0)]*top
cur = [Z(1)]*(top+1)
start = monotonic()
for h in range(1,H+1):
    for n in ns:
        if h in need[n]:
            P[n][h] = int(cur[n]-old[n])
            assert 0 < P[n][h] <= fac[n]
    if h == H:
        break
    # Pair symmetric numerator terms in the factorial-scaled Toda recurrence:
    # their combined weight is (C(d,i)-C(d,i-1))^2.
    limit = min(len(cur)-2, max(n+max(need[n])-h-1 for n in ns if max(need[n])>h))
    nxt = fac[:min(h+2,limit+1)]
    for d in range(len(nxt),limit+1):
        right = sum(w*cur[i]*cur[d+1-i] for i,w in enumerate(delta[d]))
        left = sum(sq[d][i]*old[i]*nxt[d-i] for i in range(1,d+1))
        nxt.append(right-left)
    old,cur = cur,nxt
    if h % 20 == 0:
        print("determinant",h,"seconds",round(monotonic()-start,1),flush=True)

# Independent low-index checks (LIS<=2 is Catalan).
for n in ns:
    if 1 in P[n]:
        assert P[n][1] == 1
    if 2 in P[n]:
        assert P[n][2] == comb(2*n,n)//(n+1)-1

print("n k slope first_R_depth floor(1e6*rho_previous) floor(1e6*rho_stop)"
      " n*K0 n*Kstop/2^j predicted")
for n,a,b,k in targets:
    lo = k-J-1
    row = [P[n][i] if 1 <= i <= n else 0 for i in range(lo,k+J+2)]
    last = None
    for j in range(J+1):
        if min(row)<0:
            s = next(s for s,v in enumerate(row) if v<0)
            print("EXACT NEGATIVE: n,k,depth =",n,lo+s,j,
                  "negative magnitude bit length =",(-row[s]).bit_length(),flush=True)
            raise SystemExit
        i = k-lo
        A,B = row[i]**2,row[i-1]*row[i+1]
        assert B>0
        q = 10**6*A//B
        Kscaled = n*log(A/B)/2**j  # diagnostic only
        if not j:
            K0 = Kscaled
        # Rational brackets usually decide the exact test without another large square.
        passes = (q >= 2618034 or
                  (q == 2618033 and (2*A-3*B)**2 >= 5*B**2))
        if passes or j == J:
            print(n,k,f"{a}/{b}",j if passes else "MISS",last,q,
                  f"{K0:.6f}",f"{Kscaled:.6f}",f"{2*b/a+b/(b-a):.6f}",flush=True)
            break
        last = q
        row = [v*v-u*w for u,v,w in zip(row,row[1:],row[2:])]
        lo += 1
print("total seconds",round(monotonic()-start,1))
```
