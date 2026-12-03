```python
from collections import Counter, defaultdict
from functools import cache
from math import gcd, isqrt, prod
import numpy as np

LO, HI = 8193, 262144

def H(k):
    return ((3*k - 1 - (k & 1))**2 - 1)//24

spf = list(range(HI + 1))
for p in range(2, isqrt(HI) + 1):
    if spf[p] == p:
        for n in range(p*p, HI + 1, p):
            if spf[n] == n:
                spf[n] = p

def factor(n):
    f = []
    while n > 1:
        p = spf[n]
        m = 1
        while n % p == 0:
            n //= p
            m *= p
        f.append((p, m))
    return f

def divisors(f):
    ds = [1]
    for p, m in f:
        old = ds[:]
        power = p
        while power <= m:
            ds.extend(power*d for d in old)
            power *= p
    return sorted(ds)

def unity(p, m):
    if m == 2:
        return (1,)
    if p == 2 and m >= 8:
        return (1, m//2 - 1, m//2 + 1, m - 1)
    return (1, m - 1)

@cache
def gap_limit(K):
    return max((H(k) - 1)//(k - 1) for k in range(5, K + 1))

@cache
def small_divisors(j):
    return tuple(t for t in range(1, j + 1) if j % t == 0)

def anchors(q, ds, J):
    representatives = {}
    for j in range(1, J + 1):
        n = q*j
        if n % 4 == 2 or (q % 2 == 0 and n % 8 != 0):
            continue
        # Every divisor of q*j is b*t with b|q and t|j.
        for t in small_divisors(j):
            limit = isqrt(n - 1)//t
            for b in ds:
                if b > limit:
                    break
                d = b*t
                e = n//d
                if (e - d) & 1:
                    continue
                x = (e - d)//2
                if gcd(x, q) == 1:
                    representatives[x*x % q] = x % q
    return representatives

stats = Counter()
by_R = Counter()
best = {}
pending = defaultdict(list)
sizes = Counter()

def flush(key):
    R, K = key
    batch = pending.pop(key)
    sizes.pop(key)
    qs = np.repeat(np.array([q for q, _ in batch], dtype=np.int64),
                   [len(rs) for _, rs in batch])[:, None]
    roots = np.vstack([rs for _, rs in batch])
    assert roots.shape[1] == R
    assert np.all(roots[:, 1:] > roots[:, :-1])
    squares = roots*roots
    assert np.all(squares % qs == squares[:, :1] % qs)
    base = squares//qs
    # floor((u+i*q)^2/q) = floor(u^2/q) + 2*i*u + i^2*q.
    last_period = (R + K - 2)//R
    ext = np.concatenate([base + 2*i*roots + i*i*qs
                          for i in range(last_period + 1)], axis=1)
    for k in range(5, K + 1):
        spans = ext[:, k-1:k-1+R] - base
        span = int(spans.min())
        margin = span - H(k)
        if R not in best or margin < best[R][0]:
            row, col = divmod(int(spans.argmin()), R)
            q, u = int(qs[row, 0]), int(roots[row, col])
            indices = tuple(int(i) for i in
                            ext[row, col:col+k] - base[row, col])
            best[R] = (margin, q, u*u, k, H(k), indices)
        if margin < 0:
            _, q, a, k, N, _ = best[R]
            hits = [(i, isqrt(a + q*i)) for i in range(N)
                    if isqrt(a + q*i)**2 == a + q*i]
            bench = [i for i in range(N)
                     if isqrt(1 + 24*i)**2 == 1 + 24*i]
            assert len(hits) >= k and len(bench) == k-1
            print("WIN", dict(N=N, q=q, a=a, hits=hits,
                              benchmark_indices=bench), flush=True)
            raise SystemExit
    stats["windows"] += len(roots)*R*(K-4)

for start in range(LO, HI + 1, 32768):
    stop = min(start + 32767, HI)
    for q in range(start, stop + 1):
        f = factor(q)
        local = [(m, unity(p, m)) for p, m in f]
        R = prod(len(rs) for _, rs in local)
        K = R if 2*q >= 3*R*R else 10*R - 1
        stats["steps"] += 1
        by_R[R] += 1
        if K < 5:
            stats["cutoff_only"] += 1
            continue
        if K > R:
            stats["long_cutoff_steps"] += 1
        reps = anchors(q, divisors(f), gap_limit(K))
        if not reps:
            stats["no_anchor"] += 1
            continue
        # CRT roots of 1; multiplying by a unit seed gives its entire root set.
        U = [0]
        for m, rs in local:
            h = (q//m)*pow(q//m, -1, m)
            U = [(v + h*r) % q for v in U for r in rs]
        seeds = np.fromiter(reps.values(), dtype=np.int64)
        roots = np.sort(seeds[:, None]*np.array(U, dtype=np.int64) % q, axis=1)
        key = (R, K)
        pending[key].append((q, roots))
        sizes[key] += roots.size
        stats["anchored_steps"] += 1
        stats["residue_classes"] += len(reps)
        stats["starts"] += roots.size
        if sizes[key] >= 65536:
            flush(key)
    for key in list(pending):
        flush(key)
    print("EXCLUDED", start, stop, "cumulative", dict(stats), flush=True)

assert stats["steps"] == HI - LO + 1
assert stats["cutoff_only"] + stats["no_anchor"] + stats["anchored_steps"] == stats["steps"]
print("COMPLETE", LO, HI, "step counts by R", sorted(by_R.items()))
print("Minimum tested (span-H, q, a, k, H, hit indices), by R:")
for R in sorted(best):
    print(R, best[R])
```
