```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd

def check_intervals(p):
    full = (1 << p) - 1
    def shift(mask, a):
        return ((mask << a) | (mask >> (p - a))) & full
    cases = extensions = 0
    for m in range(2, p // 2):
        for b in range(2, min(m, p // 2 - m) + 1):
            C = range(1 - m, b)
            found = []
            for t in range(2, p):
                U = sum(1 << (t * s % p) for s in C)
                V = sum(1 << ((t - 1) * s % p) for s in C)
                H = full
                for a in range(m):
                    H &= shift(U, a)
                for y in range(b):
                    H &= shift(V, y)
                while H:
                    bit = H & -H
                    found.append((t, bit.bit_length() - 1))
                    H ^= bit
            expected = [] if m != b else [((p + 1) // 2, (m - 1) * pow(2, -1, p) % p)]
            assert found == expected, (p, m, b, found, expected)
            cases += 1
            extensions += len(found)
    return cases, extensions

def check_singletons(p):
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    hist = Counter()
    for m in range(2, 6):
        for tail in combinations(range(2, p), m - 2):
            A = {0, 1, *tail}
            C = {-a % p for a in A}
            center = sum(A) * inv[m] % p
            points = [(1, 0)]
            for t in range(2, p):
                # Enumerate heights by their actual chord to the marked point.
                direct = {h for s in C for h in [s * (t - 1) % p]
                          if all((h - a) * inv[t] % p in C for a in A)}
                h = (1 - t) * center % p
                predicted = ({h} if center in A and {(h + t*a) % p for a in A} == A
                             else set())
                assert direct == predicted, (p, A, t, direct, predicted)
                points.extend((t, y) for y in direct)
            assert all((v-y)*inv[(u-t) % p] % p in C
                       for (t, y), (u, v) in combinations(points, 2))
            hist[m, len(points)] += 1
        assert max(r for mm, r in hist if mm == m) == gcd(p - 1, m - 1)
    return sorted(hist.items())

primes = [p for p in range(7, 74) if all(p % d for d in range(2, int(p**0.5) + 1))]
print("interval checks (p, normalized pairs, permissible extra points):",
      [(p, *check_intervals(p)) for p in primes], flush=True)
for p in (31, 37):
    print("singleton boundary (m, total compatible off-axis singletons) histogram:",
          p, check_singletons(p), flush=True)

@cache
def parts(n, largest):
    if n == 0:
        return ((),)
    return tuple((d,) + tail for d in range(1, min(n, largest) + 1)
                 for tail in parts(n - d, d))

def masses(n, q, largest):
    if q == 0:
        if n == 0:
            yield ()
        return
    for a in range((n + q - 1) // q, min(largest, n - q + 1) + 1):
        for tail in masses(n - a, q - 1, a):
            yield (a,) + tail

def raw(p):
    total = 0
    for m in range(3, (p - 1) // 3 + 1):
        N, Q = p - m, (p - 1) // m
        dp = [[0] * (N + 1) for _ in range(Q + 1)]
        dp[0][0] = 1
        for a in range(1, N - 1):
            for _ in parts(a, m):
                for q in range(1, Q + 1):
                    for n in range(a + q - 1, N + 1):
                        dp[q][n] += dp[q - 1][n - a]
        total += sum(dp[q][N] for q in range(3, Q + 1))
    return total

def sieve(p, strengthen):
    profile_count = Counter()
    cap_count = Counter()
    outside_hist = Counter()
    rejected_by = Counter()
    needs_test = Counter()
    no_hard_ray = 0
    for m in range(3, (p - 1) // 3 + 1):
        N = p - m
        rays = {}
        charged = {}
        for a in range(1, N - 1):
            hi = p - 1 - m - a  # An exterior point sees all m+a slice points.
            rows = []
            for w in parts(a, m):
                b = w[0]
                if m + b - 1 > hi:
                    continue
                assert p >= 2 * (m + b)
                bad = (len(w) > gcd(p - 1, m - 1) if b == 1 else
                       len(w) > 1 and w != (m, 1))
                charged[w] = bad
                lo = max(m + b - 1 + int(strengthen and bad), (m + a + 2) // 2)
                if lo <= hi:
                    nt = tuple(sum(v >= t for v in w) for t in range(m + 1))
                    rows.append((w, lo, hi, nt))
            if rows:
                rays[a] = rows
        for q in range(3, (p - 1) // m + 1):
            for mass in masses(N, q, N):
                if any(a not in rays for a in mass):
                    continue
                options = [rays[a] for a in mass]
                suffix = [0] * (q + 1)
                suffix2 = [0] * (q + 1)
                for i in reversed(range(q)):
                    suffix[i] = suffix[i+1] + min(r[1] for r in options[i])
                    suffix2[i] = suffix2[i+1] + min(2*r[1]+len(r[0]) for r in options[i])
                chosen = []

                def visit(i, first, left, left2):
                    nonlocal no_hard_ray
                    if left < suffix[i] or left2 < suffix2[i]:
                        return
                    if i < q:
                        for j in range(first, len(options[i])):
                            row = options[i][j]
                            w, k = row[:2]
                            if k + suffix[i+1] > left:
                                continue
                            chosen.append(row)
                            visit(i+1, j if i+1 < q and mass[i+1] == mass[i] else 0,
                                  left-k, left2-2*k-len(w))
                            chosen.pop()
                        return

                    bs = sorted((w[0] for w, _, _, _ in chosen), reverse=True)
                    out = []
                    def merge(i, cost):
                        if i == len(out):
                            out.append(cost)
                        else:
                            out[i] = max(out[i], cost)
                    for w, _, _, _ in chosen:
                        exterior = bs[1] if w[0] == bs[0] else bs[0]
                        for j, v in enumerate(w[q-2:]):
                            merge(j, exterior + v - 1)
                    for t in range(1, bs[1] + 1):
                        size = 1 + sum(r[3][t] for r in chosen)
                        for j in range((size + 4) // 2 - q):
                            merge(j, 2*t - 1)
                    slack = left - sum(out)
                    if slack < 0:
                        return
                    profile_count[m, q] += 1
                    outside_hist[tuple(out)] += 1
                    caps = []

                    def assign(i, free):
                        nonlocal no_hard_ray
                        if i == q:
                            cap_count["all <= budget"] += 1
                            cap_count["exactly budget"] += int(free == 0)
                            violations = [(r[0], k) for r, k in zip(chosen, caps)
                                          if charged[r[0]] and k == m + r[0][0] - 1]
                            if violations:
                                rejected_by[m, *min(violations)] += 1
                            else:
                                cap_count["passes tight-ray test"] += 1
                                hard = {(m, r[0], k) for r, k in zip(chosen, caps)
                                        if charged[r[0]]}
                                if not hard:
                                    no_hard_ray += 1
                                needs_test.update(hard)
                            return
                        w, lo, hi, _ = chosen[i]
                        floor = max(lo, caps[-1]) if i and chosen[i-1][0] == w else lo
                        for k in range(floor, min(hi, lo + free) + 1):
                            caps.append(k)
                            assign(i+1, free-(k-lo))
                            caps.pop()
                    assign(0, slack)
                # The second budget is the t=1 planar bound, without rounding.
                visit(0, 0, p-1, 2*(p-1+q)-4)
    print("p, strengthened, passing profiles, by (m,q):",
          p, strengthen, sum(profile_count.values()), sorted(profile_count.items()))
    print("outside cost vectors by profile:", sorted(outside_hist.items()))
    print("cap assignments:", dict(cap_count))
    print("one tight rejection per rejected assignment:", sorted(rejected_by.items()))
    print("positive-slack local tests needed (m, weights, cap), assignment incidence:",
          sorted(needs_test.items()))
    print("assignments with no charged ray:", no_hard_ray, flush=True)

for p in (31, 37):
    print("raw unordered profiles:", p, raw(p), flush=True)
    sieve(p, strengthen=(p == 37))
```
