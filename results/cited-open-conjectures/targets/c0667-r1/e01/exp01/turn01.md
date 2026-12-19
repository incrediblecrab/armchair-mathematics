```python
from fractions import Fraction
from functools import lru_cache

D = 1 << 68  # All reported interval endpoints are integers divided by D.

@lru_cache(None)
def spectrum(n, k, j):
    ell = n - 2*k
    assert ell >= 2 and (j == 0 or (ell >= 4 and 0 < j < k))
    a = [0]*ell
    a[0] = a[-1] = k-j
    if j:
        a[1] = a[-2] = j

    # Eliminating all 2k leaves gives chi(x) = x^(2k-ell) F_ell(x),
    # F_0=1, F_1=x^2-a[0], F_i=(x^2-a[i-1])F_{i-1}-x^2 F_{i-2}.
    # If 2k<ell, the indicated division is exact. For x>0 the leaf
    # pivots are positive, so Sturm variations count ALL eigenvalues > x.
    def above(t):
        common = min(t & -t, D)
        p, q = t//common, D//common
        pp, qq = p*p, q*q
        off2 = pp*qq
        prev, cur = 0, 1
        sign, changes = 1, 0
        for leaves in a:
            prev, cur = cur, (pp-leaves*qq)*cur - off2*prev
            if cur:
                s = 1 if cur > 0 else -1
                changes += s != sign
                sign = s
        return changes

    def isolate(rank):
        lo, hi = 0, 8*D  # lambda_2>0 here; rho^2 <= n-1 < 64.
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(mid) >= rank:
                lo = mid
            else:
                hi = mid
        return lo, hi

    r, b = isolate(1), isolate(2)
    return r, b, (r[0]-b[1], r[1]-b[0])

comets = {}
tasks = []
for n in range(21, 46):
    c = {k: spectrum(n, k, 0) for k in range((n-2)//2+1)}
    comets[n] = c
    best_lo = min(s[2][0] for s in c.values())
    assert best_lo > 0
    for k in range(3, 10):
        if n-2*k >= 4:
            # First test pairs for which BOTH endpoint comets are competitive.
            priority = Fraction(max(c[k][2][1], c[k+1][2][1]), best_lo)
            tasks.append((priority, n, k))

print("denominator", D, "cached comets", sum(map(len, comets.values())))
print("most competitive adjacent pairs (n,k,k+1):",
      [(n,k,k+1) for _,n,k in sorted(tasks)[:8]])

rows, wins, unresolved, endpoint_wins = [], [], [], []
for _, n, k in sorted(tasks):
    c = comets[n]
    best_k = min(c, key=lambda h: c[h][2][1])
    best_lo, best_hi = min(s[2][0] for s in c.values()), c[best_k][2][1]
    for j in range(1, k):
        r, b, (lo, hi) = spectrum(n, k, j)
        row = (Fraction(lo, best_hi), Fraction(hi, best_lo), n, k, j, best_k)
        rows.append(row)
        if hi < min(c[k][2][0], c[k+1][2][0]):
            endpoint_wins.append((n,k,j))
        if hi < best_lo:
            wins.append(row)
        elif lo <= best_hi:
            unresolved.append(row)

print("tested", len(rows), "strict wins", len(wins), "unresolved", len(unresolved),
      "beat both endpoint comets", len(endpoint_wins))
print("first endpoint wins", endpoint_wins[:10])
print("closest cases: n k j best_comet_k  exact outward ratio bounds / 10^6")
for lower, upper, n, k, j, h in sorted(rows)[:10]:
    print(n, k, j, h, int(lower*10**6), -((-upper*10**6)//1))

closest = min(rows)
print("global minimum candidate/best-comet ratio lies in",
      min(row[0] for row in rows), min(row[1] for row in rows))
for _, _, n, k, j, h in (wins or unresolved or [closest])[:3]:
    print("candidate (n,k,j)", (n,k,j), "(lambda1,lambda2,gap) numerators",
          spectrum(n,k,j))
    print("comparison comet k", h, "interval numerators", comets[n][h])
    print("all same-order comet gap lower numerators",
          [(i,s[2][0]) for i,s in comets[n].items()])
```
