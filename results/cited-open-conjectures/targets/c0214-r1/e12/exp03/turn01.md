```python
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, lcm

rows = tuple(range(5))
pairs = tuple(combinations(rows, 2))

def free_cofactors(lam, t):
    prefix = [0] * 5
    A = dict.fromkeys(pairs, 0)
    for u in range(2, t + 5):
        W = [comb(a - 1 + t + i - u, a - 1) if u <= t + i else 0
             for i, a in enumerate(lam)]
        for i, j in pairs:
            A[i, j] += prefix[i] * W[j] - prefix[j] * W[i]
        for i in rows:
            prefix[i] += W[i]
    out = []
    for i in rows:
        a, b, c, d = (j for j in rows if j != i)
        pf = A[a, b]*A[c, d] - A[a, c]*A[b, d] + A[a, d]*A[b, c]
        out.append((-1)**i * pf)
    return out

def ideal_count(lam, q):
    @cache
    def tails(i, prev):
        if i == 5:
            return 1
        cap = min(lam[i], max(0, prev - 1))
        return sum(tails(i + 1, a) for a in range(cap + 1))
    return sum(tails(1, a) for a in range(q, lam[0] + 1))

def direct_columns(lam, q, t):
    prev, dp = (), {(): 1}
    for col in range(1, max(i + a for i, a in enumerate(lam)) + 1):
        curr = tuple(i for i, a in enumerate(lam)
                     if i + 1 + (q if i == 0 else 0) <= col <= i + a)
        overlap = [(prev.index(i), curr.index(i)) for i in curr if i in prev]
        dp = {v: sum(n for w, n in dp.items()
                     if all(w[a] <= v[b] for a, b in overlap))
              for v in combinations_with_replacement(range(t), len(curr))}
        prev = curr
    return sum(dp.values())

results = []
candidates = []
for N in (24, 32, 40):
    lam = tuple(N + d for d in (7, 6, 3, 1, 0))
    max_m = sum(lam) - (N - 2)
    cof = [free_cofactors(lam, t) for t in range(max_m + 2)]
    assert cof[0] == [0] * 5
    for r in range(-2, 5):
        q = N + r
        m = sum(lam) - q
        terms = [[0] * 5]
        for t in range(1, m + 2):
            terms.append([
                cof[t][i] * comb(a - q + t + i - 1, a - q) if a >= q else 0
                for i, a in enumerate(lam)
            ])
        omega = list(map(sum, terms))
        assert omega[1] == 1
        assert omega[2] == ideal_count(lam, q)
        assert omega[3] == direct_columns(lam, q, 3)

        D = lcm(*range(1, m + 1))
        weights = [(-1)**(k-1) * comb(m, k) * (D // k) for k in range(1, m+1)]
        parts = [Fraction(sum(w * term[i] for w, term in zip(weights, terms[1:])), D)
                 for i in rows]
        L = sum(parts)
        norm = sum(map(abs, parts))
        rho = L / norm if norm else None

        diff = omega[:m+1]
        ck = []
        while diff:
            ck.append(diff[0])
            diff = [b - a for a, b in zip(diff, diff[1:])]
        assert all(c > 0 for c in ck[1:])
        assert omega[m+1] == sum(comb(m+1, k) * c for k, c in enumerate(ck))
        assert L == sum(Fraction((-1)**(k-1) * ck[k], k) for k in range(1, m+1))

        den = lcm(*(x.denominator for x in parts))
        nums = tuple(int(den * x) for x in parts)
        print(f"N={N} r={r:2} m={m} L={L} rho={rho} "
              f"parts={nums}/{den} Omega(2)={omega[2]}")
        results.append((N, r, L, rho))
        if L < 0:
            candidates.append((m, N, r, lam, q, L, ck[1:]))

print("Positive / zero / negative linear coefficients:",
      *(sum((L > 0) - (L < 0) == s for _, _, L, _ in results) for s in (1, 0, -1)))
print("Minimum L:", min(results, key=lambda x: x[2]))
if all(x[3] is not None for x in results):
    print("Minimum normalized sum:", min(results, key=lambda x: x[3]))
    for N in (24, 32, 40):
        print("Normalized sums, r=-2,...,4:", N,
              [f"{float(rho):.7g}" for n, r, L, rho in results if n == N])
if candidates:
    m, N, r, lam, q, L, ck = min(candidates)
    print("Negative certificate:", N, r, lam, (q,), m, L, "c_1,...,c_m =", ck)
```
