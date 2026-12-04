```python
from math import factorial
from sympy import primerange

# Extend the Robin search and cover the gaps between consecutive maximizers.
# All transcendental enclosures have integer endpoints in units of 1/S.
S = 1 << 88

def up(a, b):
    return -((-a) // b)

def box(l, h):
    return l * 10**12 // S, up(h * 10**12, S)

def log_ratio(n, d, terms, B):
    # log(n/d) = 2 atanh(z), 0 <= z = (n-d)/(n+d) <= 1/B.
    assert 0 <= (n-d)*B <= n+d and B >= 3
    k = 2*terms + 1
    assert 2*S*B**2 < k * B**k * (B**2-1)  # omitted tail < 1/S
    l, h = S*(n-d)//(n+d), up(S*(n-d), n+d)
    l2, h2 = l*l//S, up(h*h, S)
    L = U = 0
    for j in range(1, k, 2):
        L += 2*l//j
        U += up(2*h, j)
        l, h = l*l2//S, up(h*h2, S)
    return L, U+1

tab = [log_ratio(i, 32, 32, 3) for i in range(32, 65)]
log2 = tab[-1]

def logq(n, d=1):
    assert n >= d > 0
    k = n.bit_length() - d.bit_length()
    if n < d << k:
        k -= 1
    y = d << k
    i = 32*n//y
    L, U = tab[i-32]
    l, h = log_ratio(32*n, i*y, 8, 64)
    return k*log2[0]+L+l, k*log2[1]+U+h

m = 1 << 20
H = sum(S//j for j in range(1, m+1))
lm, um = logq(m)
# Refine the elementary harmonic bracket. Put v=1/(2j+1).
# The trapezoid average T=(1/j+1/(j+1))/2 equals 2v/(1-v²).
# Hence 0 <= T-log(1+1/j) <= 2v³/(1-v²) = v/(2j(j+1)).
# Summing j>=m gives gamma=H_m-log(m)-1/(2m)+error,
# with error between 0 and 1/(2m(2m+1)).
gl = max(H-logq(m+1)[1], H-um-up(S, 2*m))
gh = min(H+m-lm, H+m-lm-S//(2*m)+up(S, 2*m*(2*m+1)))

def exp01(x):
    assert 0 <= x <= S and 2*S < factorial(33)
    l = h = L = U = S
    for j in range(1, 33):
        l, h = l*x//(S*j), up(h*x, S*j)
        L += l
        U += h
    return L, U+1

el, eh = exp01(gl)[0], exp01(gh)[1]

def gap(rl, rh, nl, nh):
    L, U = logq(nl, S)[0], logq(nh, S)[1]
    return rl-up(eh*U, S), rh-el*L//S

primes = list(primerange(2, 10**6+1))
logs = {p: logq(p) for p in primes}

def threshold(p, D):
    L, U = logq(D+1, D)
    l, h = logs[p]
    return S*L//h, up(S*U, l)

end = primes[-1]
cut = threshold(end, end)
events = []
for p in primes:
    D, a = p, 1
    while True:
        l, h = threshold(p, D)
        if h < cut[0]:
            break
        assert (p, a) == (end, 1) or l > cut[1]
        events.append((l, h, p, a, D))
        D, a = p*(D+1), a+1
events.sort(reverse=True)
assert all(e[0] > f[1] for e, f in zip(events, events[1:]))
assert events[-1][2:4] == (end, 1)

# D=p+...+p^a. Changing exponent a-1 to a multiplies sigma(n)/n
# by (D+1)/D. At its exact threshold t, both adjacent integers
# maximize sigma(n)/n^(1+t), by separability over all primes.
# Larger primes have strictly smaller first thresholds.
nl = nh = 0
rl = rh = S
small_n = 1
first = None
best_l = best_h = -S
eligible = 0
for index, (_, _, p, a, D) in enumerate(events):
    if first is None:
        small_n *= p
        if small_n > 5040:
            first = small_n
    nl, nh = nl+logs[p][0], nh+logs[p][1]
    rl, rh = rl*(D+1)//D, up(rh*(D+1), D)
    if first is None:
        continue
    l, h = gap(rl, rh, nl, nh)
    if h >= 0:
        print("candidate requiring investigation:", index, p, a, box(l, h))
        raise ArithmeticError("nonnegative upper endpoint")
    eligible += 1
    best_l = max(best_l, l)
    if h > best_h:
        best_h, best_event = h, (index+1, p, a)

# Between adjacent eligible endpoints A,B, set x=log(n). The common
# maximizing value C bounds the gap above by C exp(t*x)-exp(gamma)log(x).
# This is convex for x>0 and equals the actual gap at both endpoints.
# Therefore the endpoint maximum bounds every intervening integer.
assert first == 55440
sigma = [0]*(first+1)
for d in range(1, first+1):
    for j in range(d, first+1, d):
        sigma[j] += d
assert sigma[5040]*105 == 403*5040 and sigma[first]*385 == 1612*first
for n in (5040, first):
    print("calibration", n, "gap * 10^12 in",
          box(*gap(S*sigma[n]//n, up(S*sigma[n], n), *logq(n))))

# Directly cover 5041..first; only a new ratio record can increase
# the running maximum gap, since exp(gamma)*log(log(n)) increases.
num, den = 0, 1
base_l = base_h = -10*S
records = 0
for n in range(5041, first+1):
    if sigma[n]*den <= num*n:
        continue
    num, den = sigma[n], n
    records += 1
    l, h = gap(S*num//den, up(S*num, den), *logq(n))
    assert h < 0
    base_l, base_h = max(base_l, l), max(base_h, h)

bits_lo, bits_hi = nl//log2[1]+1, nh//log2[0]+1
assert bits_lo == bits_hi
print("base ratio records", records, "base maximum * 10^12 in", box(base_l, base_h))
print("events", len(events), "eligible", eligible, "final prime", end,
      "final integer bit length", bits_lo)
print("eligible endpoint maximum * 10^12 in", box(best_l, best_h),
      "largest upper endpoint at event", best_event)
print("maximum over ALL integers from 5041 to final endpoint, * 10^12 in",
      box(max(base_l, best_l), max(base_h, best_h)))
```
