```python
from itertools import groupby
from math import comb, factorial, prod
from time import monotonic

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

start = monotonic()
targets = [*range(151, 301), 384, 512]
N = max(targets)
F = [Z(factorial(j)) for j in range(N + 1)]
rows = {n: [0] * (n + 2) for n in targets}

def exact_div(x, d):
    q, r = divmod(x, d)
    assert r == 0
    return q

# H[j] = 4**j * (j!)**2 * a_j in (35).
# W combines the m and j-m summands, counting the diagonal just once.
B, BF, W = [], [], []
pascal = [1]
for j in range(N + 1):
    b = [Z(x * x) for x in pascal]
    B.append(b)
    BF.append([v * F[j-m] for m, v in enumerate(b)])
    W.append([b[m] * (12*m*(j-m) - 4*j) // (1 + (2*m == j))
              for m in range(j//2 + 1)])
    pascal = [1, *(x+y for x, y in zip(pascal, pascal[1:])), 1]

prev = [1] + [0] * N
for ell in range(1, N + 1):
    u = F[:ell+1] + [0] * (N-ell)
    h = [0] * (N+1)
    if ell < N:
        h[ell+1] = Z(ell+1)
        u[ell+1] = F[ell+1] - 1
    for j in range(ell+2, N+1):
        w = W[j]
        s = sum(w[m] * h[m] * h[j-m] for m in range(ell+1, j//2+1))
        h[j] = exact_div(s - (4*j-6)*j*j*h[j-1],
                         j*((j-1)**2 - ell**2))
        # j*u[j] = j²*u[j-1] - sum_m binom(j,m)² H[m] u[j-m].
        # For j-m <= ell, u[j-m] is already known to equal (j-m)!.
        split = max(ell+1, j-ell)
        b, bf = B[j], BF[j]
        s = sum(b[m] * h[m] * u[j-m] for m in range(ell+1, split))
        s += sum(bf[m] * h[m] for m in range(split, j+1))
        u[j] = exact_div(j*j*u[j-1] - s, j)
    for n in targets:
        if ell <= n:
            rows[n][ell] = u[n] - prev[n]
    prev = u
    if ell % 128 == 0:
        print("CDF columns complete:", ell, "seconds:", int(monotonic()-start), flush=True)

for n, a in rows.items():
    assert min(a[1:n+1]) > 0 and sum(a) == F[n]
    assert a[1] == a[n] == 1 and a[n-1] == (n-1)**2
    assert a[2] == comb(2*n, n)//(n+1) - 1
del B, BF, W

# Compare ratios of products by integer cross-multiplication. Outward
# bounds from the leading bits avoid most full-size cross-products.
def box(factors):
    lo = hi = 1
    shift = 0
    for x in factors:
        e = max(0, x.bit_length()-60)
        v = int(x >> e)
        lo *= v
        hi *= v + (e != 0)
        shift += e
    return lo, hi, shift

def ratio(num, den):
    ln, un, en = box(num)
    ld, ud, ed = box(den)
    assert ld > 0
    return ln, un, ld, ud, en-ed, num, den

def scaled_cmp(x, y, e):
    if not x or not y:
        return (x > y) - (x < y)
    d = x.bit_length() + e - y.bit_length()
    if d:
        return d
    if e >= 0:
        x <<= e
    else:
        y <<= -e
    return (x > y) - (x < y)

def greater(r, s):
    if s is None:
        return True
    e = r[4] - s[4]
    if scaled_cmp(r[1]*s[3], s[0]*r[2], e) <= 0:
        return False
    if scaled_cmp(r[0]*s[2], s[1]*r[3], e) > 0:
        return True
    return prod(r[5])*prod(s[6]) > prod(s[5])*prod(r[6])

def floor9(r):
    return int(10**9 * prod(r[5]) // prod(r[6]))

one, third = ratio((1,), (1,)), ratio((1,), (3,))

def investigate(group):
    depths, stats = [], {}
    worst_cert = None
    zeros = 0
    for n in group:
        a = rows[n]
        t = 0
        trace = []
        while True:
            zeros += a[1:n+1].count(0)
            qs = [None] * (n+2)
            top = None
            kq = None
            zero_violation = False
            for k in range(1, n+1):
                if a[k] == 0:
                    zero_violation |= a[k-1] > 0 and a[k+1] > 0
                    continue
                qs[k] = ratio((a[k-1], a[k+1]), (a[k], a[k]))
                if greater(qs[k], top):
                    top, kq = qs[k], k
            if t == 0:
                initial_q, initial_top = qs, top
            if not zero_violation and not greater(top, third):
                depths.append((n, t))
                if worst_cert is None or greater(top, worst_cert[0]):
                    worst_cert = (top, n, kq, t)
                if n in (151, 300, 384, 512):
                    print("n =", n, "(depth, k_max_q, floor(1e9*qmax), "
                          "k_max_amp, floor(1e9*ampmax)):", trace,
                          "certificate:", (t, kq, floor9(top)), flush=True)
                break

            b = [0] + [a[k]*a[k] - a[k-1]*a[k+1] for k in range(1, n+1)] + [0]
            for k in range(1, n+1):
                if b[k] < 0:
                    print("NEGATIVE: n, k, depth =", n, k, t+1,
                          "input window =", (max(1, k-t-1), min(n, k+t+1)), flush=True)
                    return False

            # Per-depth totals, weakenings, strict local peaks away from
            # every initial global maximum, and exact maximizing records.
            st = stats.setdefault(t, [0, 0, 0, None, None])
            best = None
            for k in range(2, n):
                if not (a[k-1] and a[k] and a[k+1] and b[k]):
                    continue
                amp = ratio((b[k-1], b[k+1], a[k], a[k]),
                            (b[k], b[k], a[k-1], a[k+1]))
                st[0] += 1
                st[1] += int(greater(amp, one))
                if greater(amp, best):
                    best, ka = amp, k
                peak = (greater(qs[k], qs[k-1]) and greater(qs[k], qs[k+1])
                        and greater(initial_top, initial_q[k]))
                if peak:
                    st[2] += 1
                    if st[4] is None or greater(amp, st[4][0]):
                        st[4] = (amp, n, k)
            if best is not None:
                if st[3] is None or greater(best, st[3][0]):
                    st[3] = (best, n, ka)
                if n in (151, 300, 384, 512):
                    trace.append((t, kq, floor9(top), ka, floor9(best)))
            a, t = b, t+1

    print("group:", group[0], group[-1], "rows:", len(group), "interior/support zeros:", zeros)
    for depth, g in groupby(depths, key=lambda x: x[1]):
        ns = [n for n, _ in g]
        print("first certificate: n =", ns[0], "..", ns[-1], "depth =", depth)
    r, n, k, t = worst_cert
    print("largest q at first certificate: (n,k,t,floor(1e9*q)) =", (n,k,t,floor9(r)))
    def show(rec):
        return None if rec is None else (rec[1], rec[2], floor9(rec[0]))
    for t, (count, weak, peaks, best, best_peak) in sorted(stats.items()):
        print("t, sites, amp>1, off-initial-max peaks, max(n,k,floor1e9), peak max:",
              t, count, weak, peaks, show(best), show(best_peak))
    print("seconds:", int(monotonic()-start), flush=True)
    return True

for group in [targets[:-2], [384], [512]]:
    if not investigate(group):
        break
```
