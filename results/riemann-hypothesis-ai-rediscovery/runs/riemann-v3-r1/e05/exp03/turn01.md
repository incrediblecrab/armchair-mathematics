```python
from sympy import primerange

# Every interval endpoint is an integer in units of 2^-80.
S = 1 << 80

def ceildiv(x, y):
    return -((-x) // y)

def decimal_box(lo, hi):
    return (lo * 10**9 // S, ceildiv(hi * 10**9, S))

def twice_atanh(n, d):
    assert 0 <= 3*n <= d
    l, h = S*n//d, ceildiv(S*n, d)
    l2, h2 = l*l//S, ceildiv(h*h, S)
    v, w = l, h
    L = U = 0
    for j in range(1, 64, 2):
        L += 2*v//j
        U += ceildiv(2*w, j)
        v, w = v*l2//S, ceildiv(w*h2, S)
    # First omitted power is 65; its geometric tail is < 1/S.
    assert 18*S < 8*65*3**65
    return L, U+1

log2 = twice_atanh(1, 3)

def logq(n, d=1):
    assert n >= d > 0
    k = n.bit_length() - d.bit_length()
    if n < (d << k):
        k -= 1
    y = d << k
    l, h = twice_atanh(n-y, n+y)
    return k*log2[0]+l, k*log2[1]+h

def exp01(x):
    assert 0 <= x <= S
    v = w = L = U = S
    for j in range(1, 33):
        v, w = v*x//(S*j), ceildiv(w*x, S*j)
        L, U = L+v, U+w
    # Tail after degree 32 is at most 2/33! < 1/S.
    return L, U+1

m = 1 << 20
H = sum(S//j for j in range(1, m+1))
gl, gh = H-logq(m+1)[1], H+m-logq(m)[0]
el, eh = exp01(gl)[0], exp01(gh)[1]

def robin_gap(rl, rh, nl, nh):
    # [rl,rh] encloses sigma(n)/n; [nl,nh] encloses log n.
    L, U = logq(nl, S)[0], logq(nh, S)[1]
    return rl-ceildiv(eh*U, S), rh-el*L//S

for n, u, v in [(5040,403,105), (55440,1612,385)]:
    gap = robin_gap(S*u//v, ceildiv(S*u,v), *logq(n))
    print("calibration", n, "gap * 10^9 in", decimal_box(*gap))
    assert gap[0] > 0 if n == 5040 else gap[1] < 0

primes = list(primerange(2, 10001))
lp = {p: logq(p) for p in primes}

def threshold(p, D):
    # Incrementing exponent a-1 to a multiplies sigma(n)/n by
    # 1+1/D, where D=p*(1+p+...+p^(a-1)).
    L, U = logq(D+1, D)
    l, h = lp[p]
    return S*L//h, ceildiv(S*U, l)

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
assert all(x[0] > y[1] for x,y in zip(events, events[1:]))
assert events[-1][2:4] == (end, 1)
# Larger primes have smaller first thresholds, and each prime's
# later thresholds strictly decrease. Thus no intervening event is skipped.

n = 1
nl = nh = 0
rl = rh = S
eligible = negative = 0
best_lo = best_hi = None
for _, _, p, a, D in events:
    n *= p
    nl, nh = nl+lp[p][0], nh+lp[p][1]
    rl, rh = rl*(D+1)//D, ceildiv(rh*(D+1), D)
    if n <= 5040:
        continue
    l, h = robin_gap(rl, rh, nl, nh)
    eligible += 1
    negative += int(h < 0)
    if best_lo is None or l > best_lo:
        best_lo = l
    if best_hi is None or h > best_hi:
        best_hi = h
        closest = (eligible, p, a, n.bit_length())
    if l > 0:
        print("strict reverse inequality at eligible event", eligible, p, a)
        break

print("events", len(events), "eligible tested", eligible, "certified negative", negative)
print("maximum tested gap * 10^9 in", decimal_box(best_lo, best_hi))
print("largest upper endpoint: (eligible index, prime, exponent, n.bit_length())", closest)
print("last tested n.bit_length()", n.bit_length())
```
