```python
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt, prod

def square(n):
    return n >= 0 and isqrt(n)**2 == n

def b(m):
    j = m // 2
    return j * (3*j + (1 if m % 2 else -1)) // 2

targets = range(5, 129)
L = {m: b(m)-1 for m in targets}
H = {m: next(h for h in range(1, m)
             if (h+1)*(2*(m-1)-h) > 2*L[m]) for m in targets}
Lmax, Hmax = max(L.values()), max(H.values())
bench = [i for i in range(Lmax+2) if square(1+24*i)]
assert all(bench[m-1] == b(m) for m in targets)

def factors(n):
    f = Counter()
    p = 2
    while p*p <= n:
        while n % p == 0:
            f[p] += 1
            n //= p
        p += 1
    if n > 1:
        f[n] += 1
    return f

def divisors(f):
    ds = [1]
    for p, e in f.items():
        ds = [d*p**i for i in range(e+1) for d in ds]
    return ds

hf = {h: factors(h) for h in range(1, Hmax+1)}
eligible = {h: [m for m in targets if h <= H[m]] for h in hf}

def roots_of_one(q, primes):
    roots = [0]
    for d in (8, *primes):
        u = q//d * pow(q//d, -1, d)
        local = (1, 3, 5, 7) if d == 8 else (1, d-1)
        roots = [(r+t*u) % q for r in roots for t in local]
    assert len(set(roots)) == 128 and all(r*r % q == 1 for r in roots)
    return roots

def offsets(x, q, unity, lo, hi):
    s = x*x
    lowroot = 1 + isqrt(max(0, s+lo*q-1))
    highroot = isqrt(s+hi*q)
    hits = []
    for u in unity:
        first = lowroot + (x*u-lowroot) % q
        for z in range(first, highroot+1, q):
            hits.append((z*z-s)//q)
    return sorted(hits)

primes = [p for p in range(31, 62) if all(p%d for d in range(2, isqrt(p)+1))]
steps, stats = [], Counter()
joins, windows, best = Counter(), Counter(), Counter()
step_hist = defaultdict(Counter)

for four in combinations(primes, 4):
    q = 24*prod(four)
    steps.append(q)
    base = Counter((2, 3, *four))  # factorization of q/4
    unity = roots_of_one(q, (3, *four))
    step_best = Counter()

    for h in hf:
        M = h*q//4
        groups = defaultdict(list)
        for A in divisors(base + hf[h]):
            if A*A < M:
                x = M//A - A
                if gcd(x, q) == 1:
                    groups[x*x % q].append(x)
                    stats["unit_gap_pairs"] += 1

        for xs in groups.values():
            xs.sort()
            for i, x in enumerate(xs):
                s = x*x
                for y in xs[i+1:]:
                    k = (y*y-s)//q
                    if k+h > Lmax:
                        break
                    stats["distinct_gap_joins"] += 1
                    lo_all = k+h-Lmax
                    hits = offsets(x, q, unity, lo_all, Lmax)
                    assert {0, h, k, k+h}.issubset(hits)
                    if stats["distinct_gap_joins"] <= 10:
                        assert hits == [t for t in range(lo_all, Lmax+1)
                                        if square(s+t*q)]

                    for m in eligible[h]:
                        ell = L[m]
                        lo = k+h-ell
                        if lo > 0:
                            continue
                        joins[m] += 1
                        windows[m] += 1-lo
                        left = bisect_left(hits, lo)
                        end = bisect_right(hits, ell)
                        if end-left <= step_best[m]:
                            continue

                        # A block in [lo,ell] fits an allowed window iff
                        # its span is <= ell: start at min(0,first hit).
                        for right in range(left, end):
                            while hits[right]-hits[left] > ell:
                                left += 1
                            count = right-left+1
                            if count >= m:
                                a = s + min(0, hits[left])*q
                                N = ell+1
                                idx = [n for n in range(N) if square(a+n*q)]
                                ref = [n for n in range(N) if square(1+24*n)]
                                assert len(idx) >= m and len(ref) == m-1
                                print("WIN", (N, q, a), "indices", idx,
                                      "benchmark_indices", ref, flush=True)
                                raise SystemExit
                            if count > step_best[m]:
                                step_best[m] = count
    for m in targets:
        step_hist[m][step_best[m]] += 1
        best[m] = max(best[m], step_best[m])

assert len(set(steps)) == 70
print("steps", len(steps), "q_range", (min(steps), max(steps)),
      "step_target_pairs", len(steps)*len(targets), "Hmax", Hmax)
print("totals", dict(stats), "target_specific_joins", sum(joins.values()),
      "windows_with_multiplicity", sum(windows.values()))
print("maximum_count_in_any_joined_window", max(best.values()))
for m in (5, 6, 8, 13, 16, 32, 64, 96, 128):
    print("m,N,H,joins,windows,step_max_histogram",
          m, b(m), H[m], joins[m], windows[m], sorted(step_hist[m].items()))
```
