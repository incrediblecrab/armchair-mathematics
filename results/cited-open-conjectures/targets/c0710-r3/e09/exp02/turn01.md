```python
from math import gcd, isqrt
import numpy as np

M = 120120
families = {92: 2, 100: 3}  # number of prime powers in each half
V = {N: isqrt((N - 1) * M) // 2 for N in families}
H = max(max(V.values()) * 99, max(V.values())**3 // M)
assert H < 2**31 and max(V.values())**3 < 2**63

# Exact prime-power counts and extrema; count -1 means not coprime to M.
spf = list(range(H + 1))
for p in range(2, isqrt(H) + 1):
    if spf[p] == p:
        for n in range(p * p, H + 1, p):
            if spf[n] == n:
                spf[n] = p
count = [-1] * (H + 1)
small = [H + 1] * (H + 1)
large = [0] * (H + 1)
count[1] = 0
for n in range(2, H + 1):
    p = spf[n]
    if M % p == 0:
        continue
    r = n // p
    while r % p == 0:
        r //= p
    if count[r] >= 0:
        power = n // r
        count[n] = count[r] + 1
        small[n] = min(small[r], power)
        large[n] = max(large[r], power)
count, small, large = map(np.asarray, (count, small, large))

I, J = np.array([(i, j) for j in range(2, 100) for i in range(1, j)],
                dtype=np.int64).T
stats = {N: dict(increment_pairs=0, ordered_splits=0, positive_integral=0,
                 primitive_triples=0, starts=0, winning_starts=0)
         for N in families}
best = {N: None for N in families}
qs = {N: set() for N in families}
benchmark = {}

def root(n):
    if n < 0:
        return None
    r = isqrt(n)
    return r if r * r == n else None

for N in families:
    hits = [(t, root(1 + 24*t)) for t in range(N) if root(1 + 24*t) is not None]
    benchmark[N] = len(hits)
    print("benchmark", N, hits, "v_bound", V[N], flush=True)

for v in range(2, max(V.values()) + 1):
    for u in range(1, v):
        L = 4*u*v*(v-u)
        if L % M:
            continue
        D = J*u - I*v
        pos = D > 0
        d, ii, jj = D[pos], I[pos], J[pos]
        g = np.gcd(L, d)
        A, B = L // g, d // g
        C = A // M
        split = (A % M == 0) & (count[B] == count[C]) & (small[B] > large[C])
        for N, k in families.items():
            if v > V[N]:
                continue
            st = stats[N]
            st["increment_pairs"] += 1
            keep = np.flatnonzero(split & (count[B] == k) & (jj < N))
            st["ordered_splits"] += len(keep)
            for h in keep:
                i, j, aa, b, c = map(int, (ii[h], jj[h], A[h], B[h], C[h]))
                z, rem = divmod(i*aa, 4*u)
                x = z - b*u
                if rem or x <= 0:
                    continue
                q = aa*b
                assert q == M*b*c and gcd(aa, b) == 1
                assert x*x + i*q == (x + 2*b*u)**2
                assert x*x + j*q == (x + 2*b*v)**2
                st["positive_integral"] += 1
                if gcd(x, q) != 1:
                    continue
                st["primitive_triples"] += 1
                qs[N].add(q)

                # Offsets relative to x^2 across every window containing the triple.
                low = j - (N - 1)
                roots = [root(x*x + t*q) for t in range(low, N)]
                prefix = [0]
                for r in roots:
                    prefix.append(prefix[-1] + (r is not None))
                for s in range(N - j):
                    start = -s - low
                    m = prefix[start + N] - prefix[start]
                    st["starts"] += 1
                    st["winning_starts"] += int(m > benchmark[N])
                    if best[N] is None or m > best[N]["count"]:
                        a = x*x - s*q
                        hits = [(t, r) for t, r in enumerate(roots[start:start+N])
                                if r is not None]
                        assert len(hits) == m and all(a+t*q == r*r for t, r in hits)
                        best[N] = dict(count=m, q=q, a=a, B=b, C=c,
                                       triple=(u, v, i, j, x), s=s, hits=hits)

for N in families:
    print("N", N, stats[N], "distinct_primitive_q", len(qs[N]),
          "q_range", (min(qs[N]), max(qs[N])) if qs[N] else None)
    print("best_window_containing_recovered_triple", best[N])
```
