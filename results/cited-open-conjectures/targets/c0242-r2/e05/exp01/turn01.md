```python
from math import comb, gcd, isqrt, log
from itertools import product
from collections import Counter
from time import monotonic

LIMIT = 201
deadline = monotonic() + 235
primes = [p for p in range(2, LIMIT + 5)
          if all(p % d for d in range(2, isqrt(p) + 1))]

def prime_settles(n):
    return n + 1 - max(p for p in primes if p <= n + 1) <= 3

def kernels(N):
    h = (N + 1) // 2
    a = [(-1)**k * comb(N, k) for k in range(h)]
    R = tuple(range(h))
    plan = []
    while R:
        if monotonic() > deadline:
            raise TimeoutError
        if len(R) <= 6:
            B = R
        else:
            g = gcd(*(a[i] for i in R))
            mass = sum(abs(a[i]) for i in R)
            norm = {i: a[i] // g for i in R}
            groups = {(R[-1],)}
            for s in range(1, 7):
                groups.add(R[:s])
                groups.add(R[-s:])
            for p in primes:
                if p > N:
                    break
                m = p
                while m <= N:
                    S = tuple(i for i in R if norm[i] % m)
                    if len(S) > 6:
                        break
                    if S:
                        groups.add(S)
                    m *= p
            def score(B):
                rest = [abs(a[i]) for i in R if i not in B]
                # Floating point chooses a traversal order only.
                return ((log(gcd(*rest) // g) + log(mass / sum(rest))) / len(B),
                        -len(B), B)
            B = max(groups, key=score)
        R = tuple(i for i in R if i not in B)
        mod = gcd(*(a[i] for i in R))
        bound = sum(abs(a[i]) for i in R)
        bins = {}
        for digits in product((-1, 0, 1), repeat=len(B)):
            v = sum(a[i] * t for i, t in zip(B, digits))
            code = sum((1 if t == 1 else 2 if t == -1 else 0) << (2*i)
                       for i, t in zip(B, digits))
            bins.setdefault(v % mod if mod else v, []).append((v, code))
        plan.append((mod, bound, bins))

    out = []
    nodes = 0
    def visit(j, total, code):
        nonlocal nodes
        nodes += 1
        if nodes % 16384 == 0 and monotonic() > deadline:
            raise TimeoutError
        if j == len(plan):
            assert total == 0
            u = tuple((0, 1, -1)[(code >> (2*i)) & 3] for i in range(h))
            assert sum(x*t for x, t in zip(a, u)) == 0
            out.append(u)
            return
        mod, bound, bins = plan[j]
        for v, c in bins.get((-total) % mod if mod else -total, ()):
            if abs(total + v) <= bound:
                visit(j + 1, total + v, code | c)
    visit(0, 0, 0)
    K = set(out)
    assert len(out) == len(K) and (0,)*h in K
    assert all(tuple(-t for t in u) in K for u in K)
    return out, nodes

def test_row(N, K):
    hist = [Counter() for _ in range(3)]
    witnesses = {}
    seen = set()
    for u, v, b in product(K, K, (0, 1)):
        F = [None] * (N + 2)
        F[0] = b
        i = 0
        for edge in range(N + 1):
            s = edge % 2
            j = N + 2*s - i
            diff = (u, v)[s][min(i, j) - s]
            y = F[i] + (diff if j < i else -diff)
            if y not in (0, 1):
                break
            assert F[j] is None
            F[j] = y
            i = j
        else:
            assert i == N + 1 and None not in F
            if min(F) == max(F):
                continue
            assert tuple(F) not in seen
            seen.add(tuple(F))
            row, c = F[:], []
            while row:
                c.append(row[0])
                row = [y-x for x, y in zip(row, row[1:])]
            d = max(i for i, x in enumerate(c) if x)
            assert d < N
            for offset in (1, 2, 3):
                n = N + offset
                if offset > 1:
                    y = sum(comb(n, j)*c[j] for j in range(d + 1))
                    if y not in (0, 1):
                        break
                    F.append(y)
                deficit = n - d
                hist[offset-1][deficit] += 1
                if deficit >= 3 and (n, deficit) not in witnesses:
                    nxt = sum(comb(n+1, j)*c[j] for j in range(d+1))
                    witnesses[n, deficit] = (tuple(k for k, x in enumerate(F) if x),
                                              d, c[d], nxt)
    return hist, witnesses

done, skipped = [], []
kernel_hist, totals = Counter(), [Counter() for _ in range(3)]
attempts = nodes = 0
for N in range(1, LIMIT + 1, 2):
    if all(prime_settles(N+s) for s in (1, 2, 3)):
        skipped.append(N)
        continue
    try:
        K, visits = kernels(N)
        hist, witnesses = test_row(N, K)
    except TimeoutError:
        print("INCOMPLETE N =", N, flush=True)
        break
    done.append(N)
    nodes += visits
    attempts += 2*len(K)**2
    kernel_hist[len(K)] += 1
    for dest, src in zip(totals, hist):
        dest.update(src)
    if len(K) > 1:
        print("N, kernel count, nonconstant deficit histograms at N+1,N+2,N+3:",
              N, len(K), [dict(x) for x in hist], flush=True)
    for (n, deficit), (support, d, top, nxt) in witnesses.items():
        print("WITNESS n, deficit, one-indices, degree, highest forward difference, q(n+1):",
              n, deficit, support, d, top, nxt, flush=True)
    if any(delta >= 4 for H in hist for delta in H):
        break
print("Fully enumerated odd rows:", done)
print("Prime-skipped odd rows:", skipped)
print("Kernel-count histogram:", dict(kernel_hist))
print("Ordered pair/initial-bit attempts:", attempts, "enumeration nodes:", nodes)
print("Nonconstant (row,profile) totals by deficit at each offset:", [dict(x) for x in totals])
```
