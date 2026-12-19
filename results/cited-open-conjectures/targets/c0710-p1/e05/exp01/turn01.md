```python
from collections import Counter
from math import gcd, isqrt
import numpy as np

def H(k):
    s = 3*k - 1 - k % 2
    return (s*s - 1)//24

# Theorem 1(S) uses all integer a, nonzero integer q, and indices 0 through N-1.
# Check its benchmark column directly, without using the formula for H.
hits = [n for n in range(58) if isqrt(24*n + 1)**2 == 24*n + 1]
for lo, hi, count in [(6,7,4), (8,12,5), (13,15,6), (16,22,7),
                      (23,26,8), (27,35,9), (36,40,10), (41,51,11), (52,52,12)]:
    assert all(sum(n < N for n in hits) == count for N in range(lo, hi+1))
assert hits == [H(k) for k in range(1,14)]
print("Benchmark hit indices through 57:", hits, "; first unresolved k = 13", flush=True)

lo, hi = 262145, 1048576
spf = np.arange(hi+1, dtype=np.int32)
small_primes = []
for p in range(2, isqrt(hi)+1):
    if all(p % t for t in small_primes if t*t <= p):
        small_primes.append(p)
for p in reversed(small_primes):
    spf[p*p::p] = p

expo = np.zeros(hi+1, dtype=np.uint8)
expo[4::4] += 1
expo[8::8] += 1
for p in (2*np.flatnonzero(spf[3::2] == np.arange(3,hi+1,2)) + 3).tolist():
    expo[p::p] += 1
R = np.left_shift(np.int32(1), expo.astype(np.int32))
slack = 2*np.arange(lo, hi+1) - 3*R[lo:]**2
assert slack.min() >= 0
print("Minimum 2q-3R(q)^2:", int(slack.min()), "at q =", lo+int(slack.argmin()),
      "; maximum R(q):", int(R[lo:].max()), flush=True)
K = int(R[lo:].max())
R, spf = R.tolist(), spf.tolist()
hs = [0] + [H(k) for k in range(1,K+1)]
gap = [0,0] + [(hs[k]-1)//(k-1) for k in range(2,K+1)]

def factors(n):
    f = {}
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        f[p] = e
    return f

def divisors(f):
    ds = [1]
    for p,e in f.items():
        old = ds[:]
        pe = 1
        for _ in range(e):
            pe *= p
            ds.extend(b*pe for b in old)
    return ds

def unity_roots(f):
    xs, m = [0], 1
    for p,e in f.items():
        t = p**e
        if t == 2:
            ys = [1]
        elif p == 2 and e >= 3:
            ys = [1, t-1, t//2-1, t//2+1]
        else:
            ys = [1, t-1]
        inv = pow(m, -1, t)
        xs = [x + m*((y-x)*inv % t) for x in xs for y in ys]
        m *= t
    assert len(set(xs)) == R[m] and all(x*x % m == 1 for x in xs)
    return xs

df = [None] + [factors(d) for d in range(1,max(gap)+1)]
stats, surviving_k = Counter(), Counter()
best = None

def sweep(first, last):
    global best
    for q in range(first,last+1):
        r = R[q]
        if r < 13:
            stats["steps_R_below_13"] += 1
            continue
        stats["initial_qk"] += r-12
        f = factors(q)
        # For a fixed R(b), only the largest b can give the strongest bound.
        largest = {}
        for b in divisors(f):
            t = R[b]
            if t < r and b > largest.get(t,0):
                largest[t] = b
        bounds = sorted(largest.items(), key=lambda item: -item[1])
        ks = []
        for k in range(13,r+1):
            limit = isqrt(1 + q*(hs[k]-1)) - 1
            if all(b*((k-1)//t) <= limit for t,b in bounds):
                ks.append(k)
                surviving_k[k] += 1
        if not ks:
            stats["steps_eliminated_by_divisors"] += 1
            continue
        stats["steps_passing_divisors"] += 1
        stats["surviving_qk"] += len(ks)

        # Each residue records a representative unit root and its least
        # enumerated gap. No restriction is imposed on the period of the pair.
        anchors = {}
        for d in range(1,max(gap[k] for k in ks)+1):
            fd = f.copy()
            for p,e in df[d].items():
                fd[p] = fd.get(p,0) + e
            prod = q*d
            stats["products_factored"] += 1
            for x in divisors(fd):
                if x*x >= prod:
                    continue
                y = prod//x
                if (y-x) % 2:
                    continue
                u, v = (y-x)//2, (y+x)//2
                if gcd(u,q) != 1:
                    continue
                assert v*v-u*u == prod and u > 0
                stats["primitive_close_pairs"] += 1
                anchors.setdefault(u*u % q, (u,d))
        if not anchors:
            continue
        stats["steps_with_anchors"] += 1
        stats["anchored_residues"] += len(anchors)
        unity = unity_roots(f)
        for residue,(u,d) in anchors.items():
            xs = sorted(u*z % q for z in unity)
            assert xs[0] > 0 and len(set(xs)) == r
            xs += [x+q for x in xs]
            assert all(x*x % q == residue for x in xs)
            ns = [(x*x-residue)//q for x in xs]
            for k in ks:
                if d > gap[k]:
                    continue
                # All starts in the first positive period, including windows
                # crossing its end. Shifting both endpoints up by q increases span.
                stats["windows"] += r
                stats["period_crossing_windows"] += k-1
                span, i = min((ns[j+k-1]-ns[j],j) for j in range(r))
                margin = span-hs[k]
                if best is None or margin < best[0]:
                    roots = xs[i:i+k]
                    indices = [n-ns[i] for n in ns[i:i+k]]
                    a = roots[0]**2
                    assert len(set(indices)) == k
                    assert all(a+q*n == z*z for n,z in zip(indices,roots))
                    best = (margin, q, k, a, hs[k], indices, roots)
                    if margin < 0:
                        assert indices[-1] < hs[k]
                        assert sum(isqrt(1+24*n)**2 == 1+24*n for n in range(hs[k])) == k-1
                        print("CERTIFIED WIN (margin,q,k,a,N,indices,roots):", best, flush=True)
                        return True
    return False

for first in range(lo,hi+1,131072):
    last = min(first+131071,hi)
    if sweep(first,last):
        break
    print("Completed through", last, "; cumulative surviving (q,k):",
          stats["surviving_qk"], "; windows:", stats["windows"], flush=True)
else:
    assert stats["steps_R_below_13"] + stats["steps_eliminated_by_divisors"] + stats["steps_passing_divisors"] == hi-lo+1
    assert stats["surviving_qk"] == sum(surviving_k.values())
    print("NO WIN; completed reduced-step interval:", (lo,hi))
print("Counts:", dict(stats))
print("Divisor survivors by k:", sorted(surviving_k.items()))
print("Least margin among tested windows (margin,q,k,a,H(k),indices,roots):", best)
```
