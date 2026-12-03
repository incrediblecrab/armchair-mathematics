```python
from math import factorial, comb, gcd
from time import monotonic
import numpy as np
from sympy import prevprime

start = monotonic()
T = 301
fac = [factorial(t) for t in range(2*T + 1)]
idx = np.arange(2*T + 1, dtype=np.int64)
primes, Q = [], 1
p = 1 << 26
while Q <= fac[T]:
    p = int(prevprime(p))
    primes.append(p)
    Q *= p

# Each convolution sums at most 603 products of residues below 2^26.
assert (2*T + 1) * (1 << 52) < (1 << 63)

def conv(a, b, length):
    return np.convolve(a[:length], b[:length])[:length]

def modular_columns(p):
    L = 2*T
    e = np.empty(L + 1, dtype=np.int64)
    e[L] = pow(fac[L], -1, p)
    for i in range(L, 0, -1):
        e[i-1] = int(e[i]) * i % p
    em = e.copy()
    em[1::2] = (-em[1::2]) % p
    fsq = np.array([v*v % p for v in fac[:T+1]], dtype=np.int64)

    # Work with A_k = exp(-z) F_k - 1, of order at least k+1.
    # This removes the common prefix without losing any LIS counts.
    b = em.copy()
    b[0] = 0
    a = conv(em, e*e % p, L) % p
    a[0] = 0
    assert a[1] == 0
    for k in range(1, T):
        s = k + 1
        top = L - k - 1
        # (1+b) A_{k+1} = 2a-b+(z a')' + a(a+(z a')') - z(a')^2.
        v = (a[:top+1] + idx[1:top+2]**2 * a[1:top+2]) % p
        H = (a[:top+1] + v - b[:top+1]) % p
        low = 2*s - 1
        if low <= top:
            h = top - low + 1
            da = idx[s:s+h] * a[s:s+h] % p
            H[low:] = (H[low:] + conv(a[s:], v[s-1:], h)
                       - conv(da, da, h)) % p
        assert not H[:s+1].any()

        # Divide by 1+b via (1-b)(1+b^2)(1+b^4)..., truncated exactly.
        r = H[s+1:]
        step, w, sign = k, b[k:], -1
        while step < len(r):
            h = len(r) - step
            r[step:] = (r[step:] + sign * conv(w, r, h)) % p
            if 2*step < len(r):
                w = conv(w, w, len(r)-2*step) % p
            step *= 2
            sign = 1

        # P_{t,s} = (t!)^2 [z^t] exp(z)(A_s-A_{s-1}).
        col = conv(e, (H[s:T+1]-a[s:T+1]) % p, T-s+1) % p
        yield s, col * fsq[s:] % p
        b, a = a, H

cols = [np.zeros(T-k+1, dtype=object) for k in range(T+1)]
for j, p in enumerate(primes, 1):
    q = Q // p
    weight = q * pow(q, -1, p)
    for k, residues in modular_columns(p):
        cols[k] += residues.astype(object) * weight
    if j % 20 == 0:
        print("CRT primes", j, "/", len(primes), "seconds", round(monotonic()-start), flush=True)

P = [[1]]
for t in range(1, T+1):
    row = [0, 1] + [int(cols[k][t-k] % Q) for k in range(2, t+1)]
    assert sum(row) == fac[t] and min(row[1:]) > 0 and row[-1] == 1
    if t >= 2:
        assert row[2] + 1 == comb(2*t, t)//(t+1)
        assert row[-2] == (t-1)**2
    P.append(row)

# Independent Robinson-Schensted check of every entry through size 45.
dims = {(): 1}
for t in range(1, 46):
    nxt = {}
    for shape, f in dims.items():
        for i, v in enumerate(shape):
            if i == 0 or shape[i-1] > v:
                child = shape[:i] + (v+1,) + shape[i+1:]
                nxt[child] = nxt.get(child, 0) + f
        child = shape + (1,)
        nxt[child] = nxt.get(child, 0) + f
    ref = [0]*(t+1)
    for shape, f in nxt.items():
        ref[shape[0]] += f*f
    assert ref == P[t], t
    dims = nxt
del dims, nxt, cols
print("Full rows through", T, "verified; RSK agrees through 45; seconds",
      round(monotonic()-start), flush=True)

def kar(x, y):
    n = len(x)
    if n <= 22:
        return np.convolve(x, y)
    h = n//2
    lo = kar(x[:h], y[:h])
    hi = kar(x[h:], y[h:])
    mid = kar(x[:h]+x[h:], y[:h]+y[h:]) - lo - hi
    out = np.empty(2*n-1, dtype=object)
    out[:n-1], out[n-1], out[n:] = lo, 0, hi
    out[h:h+n-1] += mid
    return out

def products(n, gaps):
    block = 1
    while (n+1+block-1)//block > 22:
        block *= 2
    size = ((n+block)//block)*block
    x = np.zeros(size, dtype=object)
    x[:n+1] = P[n]
    out = {}
    for g in gaps:
        y = np.zeros(size, dtype=object)
        y[:n-g+1] = P[n-g]
        out[g] = kar(x, y)[:2*n-g+1]
    return out

# Store (D,B,m,n,d); compare D/B exactly, equivalently comparing A/B.
def better(u, v):
    return v is None or u[0]*v[1] < v[0]*u[1]

def show(label, u):
    D, B, m, n, d = u
    g = gcd(D, B)
    print(label, "(m,n,d) =", (m,n,d), "r =", m+n-d,
          "A/B =", (B+D)//g, "/", B//g, "D/B approximately", D/B, flush=True)

best = core = oddcore = None
positive = zero = pairs = endpoints = corecount = 0
locations = {}
cur = products(45, range(9))
for n in range(45, 301):
    nxt = products(n+1, range(11) if n < 300 else range(2, 11))
    local = None
    for gap in range(9):
        m = n-gap
        A, B = nxt[gap+2], cur[gap]
        assert len(A) == len(B) == m+n+1
        assert A[0] == A[1] == B[0] == B[1] == 0
        assert A[2] == B[2] == A[-1] == B[-1] == 1
        assert A[-2]-B[-2] == 2*(gap+1)
        pairs += 1
        endpoints += 2
        for d in range(3, m+n):
            b = B[d]
            D = A[d]-b
            assert b > 0
            if D < 0:
                def direct(i, j):
                    return sum(P[i][a]*P[j][d-a]
                               for a in range(max(1,d-j), min(i,d-1)+1))
                assert (A[d], b) == (direct(m-1,n+1), direct(m,n))
                print("NEGATIVE; independently recompute Gessel determinants next:",
                      "m,n,d =", m,n,d, "A =", A[d], "B =", b, "D =", D, flush=True)
                raise SystemExit
            positive += D > 0
            zero += D == 0
            u = (D,b,m,n,d)
            if better(u, best):
                best = u
            if d > 24 and m+n-d > 14:
                corecount += 1
                if better(u, local):
                    local = u
                if d % 2 and better(u, oddcore):
                    oddcore = u
    if better(local, core):
        core = local
    _, _, lm, ln, ld = local
    key = (ln-lm, lm+ln-ld)
    locations[key] = locations.get(key, 0) + 1
    if n in (45, 100, 150, 200, 250, 300):
        print("through n =", n, "positive =", positive, "interior zero =", zero,
              "local core minimum at", (lm,ln,ld), "D/B approximately", local[0]/local[1],
              "seconds", round(monotonic()-start), flush=True)
    cur = nxt

assert pairs == 256*9 and positive+zero == sum(2*n-g-3 for n in range(45,301) for g in range(9))
print("pairs", pairs, "positive", positive, "interior zero", zero,
      "support endpoint equalities", endpoints, "core coefficients", corecount)
show("All interior degrees", best)
show("d >= 25 and r >= 15", core)
show("Odd d >= 25 and r >= 15", oddcore)
print("Core minimizer (n-m,r) frequencies across n:", locations)
```
