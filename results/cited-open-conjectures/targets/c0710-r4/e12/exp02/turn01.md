```python
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt, prod

lengths = (70, 77)
primes = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
dfac = ({}, {2: 1}, {3: 1}, {2: 2}, {5: 1}, {2: 1, 3: 1})

def certificate(N, a, q):
    hits = []
    for i in range(N):
        t = a + i*q
        if t >= 0:
            r = isqrt(t)
            if r*r == t:
                hits.append((i, r))
    return hits

bench = {N: len(certificate(N, 1, 24)) for N in lengths}
assert bench == {70: 13, 77: 14}
print("benchmark", bench, flush=True)

def merged(spans):
    spans.sort()
    lo, hi = spans[0]
    for x, y in spans[1:]:
        if x > hi + 1:
            yield lo, hi
            lo, hi = x, y
        else:
            hi = max(hi, y)
    yield lo, hi

hist = {N: Counter() for N in lengths}
best = {N: (-1, None) for N in lengths}
active_steps = Counter()
steps = 0

for P in combinations(primes, 5):
    base = prod(P)
    for alpha in range(7):
        for beta in range(4):
            q = base * (2**alpha) * (3**beta)
            steps += 1
            qfac = {p: 1 for p in P}
            qfac.update({2: alpha, 3: beta})
            spans = {N: defaultdict(list) for N in lengths}
            for d, add in enumerate(dfac, 1):
                fac = qfac.copy()
                for p, e in add.items():
                    fac[p] = fac.get(p, 0) + e
                e2 = fac[2]
                if e2 == 1:
                    continue
                odd = (e2 == 0)
                n = d*q
                if not odd:
                    fac[2] -= 2
                    n //= 4
                divs = [1]
                for p, e in fac.items():
                    for_power = divs
                    for _ in range(e):
                        for_power = [p*t for t in for_power]
                        divs.extend(for_power)
                limit = isqrt(n)
                buckets = defaultdict(list)
                for f in divs:
                    if f <= limit:
                        g = n // f
                        r = (g-f)//2 if odd else g-f
                        k, c = divmod(r*r, q)
                        buckets[c].append(k)
                for c, starts in buckets.items():
                    if len(starts) < 2:
                        continue
                    starts.sort()
                    # Any window containing two starts contains adjacent starts.
                    for k, kp in zip(starts, starts[1:]):
                        for N in lengths:
                            lo = kp + d - (N-1)
                            if lo <= k:
                                spans[N][c].append((lo, k))
            for N in lengths:
                active_steps[N] += bool(spans[N])
                for c, intervals in spans[N].items():
                    for lo, hi in merged(intervals):
                        a0 = c + lo*q
                        bits = [t >= 0 and isqrt(t)**2 == t
                                for t in range(a0, a0 + (hi-lo+N)*q, q)]
                        score = sum(bits[:N])
                        for off in range(hi-lo+1):
                            if off:
                                score += bits[off+N-1] - bits[off-1]
                            hist[N][score] += 1
                            if score > best[N][0]:
                                a = a0 + off*q
                                hits = certificate(N, a, q)
                                assert len(hits) == score
                                best[N] = (score, (N, a, q, hits))
                                if score > bench[N]:
                                    print("COUNTEREXAMPLE", best[N], flush=True)
            if steps % 5544 == 0:
                print("completed steps", steps, "best",
                      {N: best[N][0] for N in lengths}, flush=True)

assert steps == 22176
for N in lengths:
    print("N", N, "steps", steps, "steps_with_candidate_windows", active_steps[N],
          "distinct_windows_by_hit_count", sorted(hist[N].items()),
          "best_repeated_gap_window", best[N], flush=True)
```
