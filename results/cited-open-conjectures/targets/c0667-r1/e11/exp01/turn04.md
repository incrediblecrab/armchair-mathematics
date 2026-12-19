```python
# Each run has a fresh filesystem. This block recomputes the whole bucket screen.
from functools import lru_cache
from fractions import Fraction
from math import isqrt
from collections import Counter

B, Q, P, A = 1 << 104, 1 << 16, 1 << 60, 1 << 384
Q2, Q4 = Q**2, Q**4
UN = dict(zip(range(61, 67), (4393828086499, 1464609362168, 488203120724,
                               162734373576, 54244791193, 18071626959)))
assert max(UN.values()) * Q < B

@lru_cache(None)
def broom(k, d):
    # Bounds on Q*max(2,rho) for a broom with k leaves and a d-edge handle.
    if 2*(d+2) >= k*(d+1):
        return 2*Q, 2*Q
    lo, hi = 2*Q, 9*Q
    while hi-lo > 1:
        s = (lo+hi)//2
        a, b = tail(s, d)
        f = (s*s-k*Q2)*b - s*Q2*a
        if f == 0:
            return s, s
        if f > 0:
            hi = s
        else:
            lo = s
    return lo, hi

@lru_cache(maxsize=60000)
def tail(s, d):
    a, b = 0, 1
    for _ in range(d):
        a, b = b, s*b-Q2*a
    return a, b

@lru_cache(None)
def transfer(d, s):
    b = tail(s, d)[1]
    return (A << (32*d)) // (b*b)

def coarse(n):
    # Reparent every off-path child to a Perron maximum p: no Rayleigh
    # loss, and the result is broom(k,d). The trivial mass at p is >=1/h.
    for h in range(5, n//2+1):
        j = n-h
        for k in range(3, h):
            d = h-k-1
            r = broom(k, d)[1]
            if r <= 2*Q:
                continue
            for v in range(k if h == j else 3, j):
                e = j-v-1
                s = broom(v, e)[1]
                if s <= 2*Q:
                    continue
                x, y = min(r, s+1), min(s, r+1)
                a, b = transfer(d, x)//h, transfer(e, y)//j
                if a*b*B**2 <= 64*(A*UN[n])**2:
                    yield (k, d), (v, e)

def twohub_ok(s, a, b, j):
    # Certify radius <= s/Q of two adjacent hubs with a,b leaves
    # and a j-edge bare tail at the first hub, by PSD Schur reduction.
    prev, cur = tail(s, j)
    ss = s*s
    f = (ss-a*Q2)*cur - s*Q2*prev
    g = ss-b*Q2
    return f > 0 and g > 0 and f*g >= Q2*ss*cur

def cap(k, d, t, old):
    v = k-t
    def ok(s):
        return (twohub_ok(s, v-1, t, d) and
                (not d or twohub_ok(s, t, v, d-1)))
    if not ok(old):
        return old
    lo, hi = 2*Q, old
    if ok(lo):
        return lo
    while hi-lo > 1:
        mid = (lo+hi)//2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi

@lru_cache(None)
def classes(k, d):
    # t counts off-path children not adjacent to p. Retain t of their
    # parents at the largest non-p coordinate M, and bound the other
    # parents by p. Assign the largest k-t off-path children to p.
    # If M is off-path this yields two adjacent hubs. If M is on the
    # handle, moving its leaf load to site 1 maximizes the upper radius:
    # above the base broom radius, left cavity responses are >= q while
    # bare right responses are < q, where z=q+1/q, q<=1, since k-t>=2.
    # The base diagonal resolvent therefore decreases along the handle.
    # The same argument retaining fewer than t defects justifies reusing hi.
    hi = broom(k, d)[1]
    out = []
    for t in range(k+int(d > 0)-2):
        v = k-t
        hi = min(hi, (v+int(d > 0))*Q)
        if t:
            hi = cap(k, d, t, hi)
        lo = max(2*Q+Q//162, broom(v, d)[0])
        if lo <= hi:
            out.append((t, lo, hi))
    return out

@lru_cache(None)
def deletion(d, t):
    if d <= 1:
        return t*Q2
    return min((d-1+t)*Q2, 2*Q2+isqrt((t*t+4)*Q4-1)+1)

@lru_cache(maxsize=300000)
def mass(k, d, t, l, h):
    # Lower numerator for A*m_attachment. All divisions round down.
    order = k+d+1
    m = max(P//order, P*l*(l-Q)//(2*Q*((order-1)*Q-l)))
    if l <= 4*Q:
        m = max(m, 2*P*(l-2*Q)//(k*Q))
    else:
        m = max(m, P*l*l//(4*k*Q2))
    diff = l*l-deletion(d, t)
    if diff > 0:
        D = diff*diff
        m = max(m, P*D//(2*(D+(t+int(d >= 2))*Q4)))
    return transfer(d, h)*m//P

for n in range(61, 67):
    den = (UN[n]*A)**2
    best, count, bad, zeros = None, 0, [], []
    for (k, d), (v, e) in coarse(n):
        for t, l, h in classes(k, d):
            for f, b, c in classes(v, e):
                if (k, d) == (v, e) and f < t:
                    continue
                if max(l, b) > min(h, c):  # delta >= 1/Q > U
                    continue
                left = mass(k, d, t, max(l, b-1), min(h, c+1))
                right = mass(v, e, f, max(b, l-1), min(c, h+1))
                prod = left*right
                key = (k, d, t, v, e, f)
                if t or f or not d or not e:
                    count += 1
                    item = (prod, key, left, right)
                    if best is None or item < best:
                        best = item
                    if prod*B**2 <= den:
                        bad.append(key)
                elif prod*B**2 <= den:
                    zeros.append((k, d, v, e))
    prod, key, left, right = best
    rat = Fraction(prod*B**2, den)
    print("n", n, "positive overlapping buckets after coarse", count,
          "min floor(1e6*ratio)", 10**6*rat//1, "bucket", key,
          "mass lower numerators over A", left, right, flush=True)
    print("positive survivors", len(bad), bad[:30],
          "broom survivors grouped by leaf counts",
          sorted(Counter((k, v) for k, d, v, e in zeros).items()), flush=True)
    print("broom cut list", zeros, flush=True)
```
