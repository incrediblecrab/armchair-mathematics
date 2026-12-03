```python
from bisect import bisect_left
from collections import Counter
from math import comb, isqrt
import sys
import time
import numpy as np

LO, HI = 8193, 32767
P = (1 << 61) - 1
L30, L31 = (1 << 30) - 1, (1 << 31) - 1
sys.set_int_max_str_digits(0)

prime = bytearray(b"\x01") * (HI + 2)
prime[:2] = b"\x00\x00"
for d in range(2, isqrt(HI + 1) + 1):
    if prime[d]:
        prime[d*d::d] = bytes(len(prime[d*d::d]))

fac = [1] * (HI + 1)
for i in range(1, HI + 1):
    fac[i] = fac[i-1] * i % P
invfac = [1] * (HI + 1)
invfac[HI] = pow(fac[HI], -1, P)
for i in range(HI, 0, -1):
    invfac[i-1] = invfac[i] * i % P
fac = np.array(fac, dtype=np.uint64)
invfac = np.array(invfac, dtype=np.uint64)

def reduce61(z):
    r = (z & P) + (z >> 61)
    return np.where(r >= P, r - P, r)

def mul(x, y):
    # Split at bit 31; 2^62 = 2 mod P. The unreduced sum fits uint64.
    xl, xh, yl, yh = x & L31, x >> 31, y & L31, y >> 31
    cross = xl*yh + xh*yl
    return reduce61(xl*yl + ((cross & L30) << 31) + (cross >> 30) + 2*xh*yh)

def mul_small(x, s):
    cross = (x >> 31)*s
    return reduce61((x & L31)*s + ((cross & L30) << 31) + (cross >> 30))

def moments(F, order, count):
    out = [0] * count
    z = 1
    for k in range(order + 1):
        if F[k]:
            term = z
            for j in range(count):
                out[j] += term
                term *= k
        if k < order:
            z = -(z * (order-k) // (k+1))
    return out

def verify(n, N, abc):
    left = [(N-t)//2 for t in abc]
    pos = sorted(left + [N-k for k in left])
    assert len(set(pos)) == 6
    F = bytearray(n+1)
    if N == n:
        for k in pos:
            F[k] = 1
        label = "support"
    else:
        label = "jumps F(k+1)-F(k), F(0)=0"
        jumps = set(pos)
        for k in range(n):
            F[k+1] = F[k] ^ (k in jumps)
    m = moments(F, n, 4)
    if any(m):
        print("Rejected vector hit:", n, label, pos,
              "first nonzero original moment index", next(j for j in range(4) if m[j]),
              "residues", [v % P for v in m], flush=True)
        return False
    for d in range(n-4, -1, -1):
        diff = (-1)**d * moments(F, d, 1)[0]
        if diff:
            print("COUNTEREXAMPLE:", n, label, pos, "moments", m,
                  "degree", d, "forward difference at zero", diff, flush=True)
            return True
    raise AssertionError("nonconstant profile had no nonzero difference")

examples = Counter()

def search(n, N, central):
    t0 = 1 if N % 2 else 2
    k0 = (N-t0)//2
    t = np.arange(t0, N+1, 2, dtype=np.uint64)
    C = mul(fac[N:N+1], mul(invfac[k0::-1], invfac[N-k0:N+1]))
    x = mul_small(C, t)
    y = mul_small(x, t*t)
    assert int(x[0]) == t0*central % P and int(x[-1]) == N and int(y[-1]) == N**3 % P

    # W(s+2)>W(s) iff (s+1)^2<N+1. Compare actual integers, not residues.
    rising, caps = [], []
    B, w0 = central, t0*central
    for b in range(t0, N, 2):
        wb = b*B
        if b != t0 and wb <= w0:
            break
        caps.append(bisect_left(rising, wb))
        if (b+1)**2 < N+1:
            rising.append(wb)
        k = (N-b)//2
        B = B*k // (N-k+1)
    bi, ai = np.nonzero(np.arange(len(rising))[None, :] < np.asarray(caps)[:, None])

    # Hash V by its first coordinate. A bucket stores ALL indices;
    # neither a bucket collision nor a first-coordinate match certifies a hit.
    nb = 1 << (len(t)-1).bit_length()
    h = (x & (nb-1)).astype(np.intp)
    order = np.argsort(h, kind="stable")
    start = np.empty(nb+1, dtype=np.intp)
    start[0] = 0
    np.cumsum(np.bincount(h, minlength=nb), out=start[1:])
    tx = reduce61(x[bi] + P - x[ai])
    bucket = (tx & (nb-1)).astype(np.intp)
    cur, end = start[bucket], start[bucket+1]
    q = np.flatnonzero(cur < end)
    one = both = verified = 0
    while q.size:
        ci = order[cur[q]]
        match = (ci > bi[q]) & (x[ci] == tx[q])
        for j, c in zip(q[match], ci[match]):
            one += 1
            a, b = ai[j], bi[j]
            residue = (int(y[b]) - int(y[a]) - int(y[c])) % P
            abc = (int(t[a]), int(t[b]), int(t[c]))
            if not residue:
                both += 1
                verified += verify(n, N, abc)
            elif examples[N == n] < 2:
                examples[N == n] += 1
                print("Linear-only hit: n,N,a,b,c,cubic residue",
                      n, N, *abc, residue, flush=True)
        cur[q] += 1
        q = q[cur[q] < end[q]]
    return (1, len(t), len(ai), one, both, verified)

stats, excluded = {}, Counter()
m = (LO-1)//2
middle = comb(2*m, m)
clock = time.monotonic()
print("Counts: rows, radii hashed, eligible (a,b), linear hits with c>b,"
      " two-coordinate hits with c>b, verified profiles", flush=True)
for n in range(LO, HI+1, 2):
    m = (n-1)//2
    band = (n-LO)//8192
    if prime[n] or prime[n-2]:
        excluded[band] += 1
    else:
        for label, N, central in (
            ("support", n, middle*n//(m+1)),
            ("jumps", n-1, middle*m//(m+1)),
        ):
            s = stats.setdefault((band, label), [0]*6)
            for i, v in enumerate(search(n, N, central)):
                s[i] += v
    middle = middle*2*n//(m+1)
    if n == HI or (n-LO+2) % 8192 == 0:
        print("Band", LO+8192*band, n, "prime-excluded", excluded[band],
              {label: stats[band, label] for label in ("support", "jumps")},
              "seconds", round(time.monotonic()-clock, 1), flush=True)
print("TOTAL", {label: [sum(s[i] for (b, l), s in stats.items() if l == label)
                         for i in range(6)] for label in ("support", "jumps")},
      "prime-excluded", sum(excluded.values()), flush=True)
```
