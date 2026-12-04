```python
from math import isqrt
import numpy as np

# Cover blocks of adjacent maximizers without sorting or individually testing
# the first-exponent events for the roughly 50 million primes up to 10^9.
X0, X = 999983, 10**9
S, Q = 1 << 88, 1 << 60

def up(a, b):
    return -((-a) // b)

def atanh2(n, d, terms):
    lo, hi = S*n//d, up(S*n, d)
    lo2, hi2 = lo*lo//S, up(hi*hi, S)
    l = h = 0
    for j in range(1, 2*terms, 2):
        l += 2*lo//j
        h += up(2*hi, j)
        lo, hi = lo*lo2//S, up(hi*hi2, S)
    return l, h+1

for B, terms in [(3, 32), (64, 8)]:
    k = 2*terms+1
    assert 2*S*B**2 < k*B**k*(B**2-1)

tab = [atanh2(i-32, i+32, 32) for i in range(32, 65)]
log2 = tab[-1]

def logq(n, d=1):
    assert n >= d > 0
    k = n.bit_length() - d.bit_length()
    if n < d << k:
        k -= 1
    y = d << k
    i = 32*n//y
    a, b = 32*n-i*y, 32*n+i*y
    assert 0 <= 64*a <= b
    l, h = atanh2(a, b, 8)
    L, U = tab[i-32]
    return k*log2[0]+L+l, k*log2[1]+U+h

m = 1 << 20
# H_m-log(m)-1/(2m) <= gamma by the trapezoid bound for 1/x.
gamma_lo = sum(S//j for j in range(1, m+1)) - logq(m)[1] - up(S, 2*m)

isp = bytearray(b'\x01')*(X0+1)
isp[:2] = b'\x00\x00'
for p in range(2, isqrt(X0)+1):
    if isp[p]:
        isp[p*p::p] = b'\x00'*((X0-p*p)//p+1)
primes = [p for p in range(2, X0+1) if isp[p]]
assert primes[-1] == X0 and 2*isqrt(X)+2 < X0

# N_x uses every exponent increment whose threshold is >= t_x,
# where t_x = log(1+1/x)/log(x). First increments are exactly p <= x.
# At exponent a>=2, D=p+...+p^a and the threshold is log(1+1/D)/log(p).
# For p>2 sqrt(X), D>4X and log(p)>log(X)/2, so the threshold
# is < 1/(2X log X) <= t_X. Such increments can be ignored.
first_ln_lo = first_lr_hi = 0
extra_lo, extra_hi = [], []
cut_lo = S*S//((X+1)*logq(X)[1])
for p in primes:
    lp, hp = logq(p)
    first_ln_lo += lp
    first_lr_hi += logq(p+1, p)[1]
    if p > 2*isqrt(X)+2:
        continue
    D = p*(p+1)
    while True:
        lr, hr = logq(D+1, D)
        lt, ht = S*lr//hp, up(S*hr, lp)
        if ht < cut_lo:
            break
        extra_lo.append((lt, lp))
        extra_hi.append((ht, hr))
        D = p*(D+1)

extra_lo.sort(reverse=True)
extra_hi.sort(reverse=True)
i = j = extra_ln_lo = extra_lr_hi = 0

def extra(x, lx, hx):
    global i, j, extra_ln_lo, extra_lr_hi
    # Lower sums include only certain events; upper sums include all
    # possible events. Exact ordering of overlapping enclosures is immaterial.
    tl, th = S*S//((x+1)*hx), up(S*S, x*lx)
    while i < len(extra_lo) and extra_lo[i][0] >= th:
        extra_ln_lo += extra_lo[i][1]
        i += 1
    while j < len(extra_hi) and extra_hi[j][0] >= tl:
        extra_lr_hi += extra_hi[j][1]
        j += 1
    return extra_ln_lo, extra_lr_hi

x = X0
lx, hx = logq(x)
ln_lo = first_ln_lo + extra(x, lx, hx)[0]
worst, blocks, nprimes = S, 0, len(primes)
while x < X:
    end = min(X, x + (1 << 21))
    start = x+1
    sieve = np.ones(end-x, dtype=np.bool_)
    for p in primes:
        if p*p > end:
            break
        k = max(p*p, up(start, p)*p)
        sieve[k-start::p] = False
    ps = (np.flatnonzero(sieve) + start).astype(np.uint64)
    nprimes += len(ps)
    # log(1+1/p) <= 1/p. Sum upper bounds in units of 1/Q.
    # This integer bound prevents modular overflow in the prefix sums.
    assert len(ps)*(Q//start+1) < 1 << 64
    pref = np.empty(len(ps)+1, dtype=np.uint64)
    pref[0] = 0
    np.cumsum(np.uint64(Q)//ps + np.uint64(1), out=pref[1:])

    walls = []
    y = x
    while y < end:
        y = min(end, y+max(1, isqrt(y)//4))
        walls.append(y)
    counts = np.searchsorted(ps, np.asarray(walls, dtype=np.uint64), side='right')
    prev_count = prev_sum = 0
    for y, count in zip(walls, counts.tolist()):
        subtotal = int(pref[count])
        first_lr_hi += (subtotal-prev_sum)*(S//Q)
        first_ln_lo += (count-prev_count)*lx
        ly, hy = logq(y)
        eln, elr = extra(y, ly, hy)

        # Let A=N_x, B=N_y and r(n)=sigma(n)/n. By the primewise
        # maximizing property at t_y>0, for every A<=n<=B,
        # r(n) <= r(B)*(n/B)^t_y <= r(B). Also log log n >= log log A.
        # Thus this bounds log(e^gamma * log(log(n)) / r(n)) from below.
        margin = gamma_lo + logq(logq(ln_lo, S)[0], S)[0] - (first_lr_hi+elr)
        if margin <= 0:
            raise ArithmeticError(("block not certified", x, y, blocks))
        if margin < worst:
            worst, worst_block = margin, (x, y)
        ln_lo = first_ln_lo+eln
        x, lx = y, ly
        prev_count, prev_sum = count, subtotal
        blocks += 1

assert nprimes == 50847534
print("extension ends at parameter", x, "with", nprimes, "primes and", blocks, "certified blocks")
print("lower bound on log(Robin RHS / divisor ratio) throughout extension, in units 10^-12:",
      worst*10**12//S, "least lower bound at", worst_block)
print("combining with turn 2 excludes every integer from 5041 through 2^", ln_lo//log2[1])
```
