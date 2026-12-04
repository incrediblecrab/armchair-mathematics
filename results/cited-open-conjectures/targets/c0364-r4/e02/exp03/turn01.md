```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb

def triple(gaps, t, m):
    lam = tuple(t * sum(gaps[i:]) for i in range(5))
    mu = (2*t, t, t, t, 0)
    nu = tuple(a+b for a, b in zip(lam, (2*t-m, t, t, t, m)))
    return lam, mu, nu

@cache
def lr(lam, mu, nu):
    # Enumerate skew LR tableaux by row multiplicities, independently of Pieri.
    content = mu[:4]
    def rows(r, above, used):
        n = nu[r] - lam[r]
        remaining = tuple(c-u for c, u in zip(content, used))
        # In reverse row order, all j's are read before any (j-1)'s.
        caps = tuple(min(remaining[j], used[j-1]-used[j] if j else n)
                     for j in range(4))
        # Lower entries <= j must end under upper entries < j or inner cells.
        ends = tuple(lam[r-1] - lam[r] + sum(above[:j]) if r else n
                     for j in range(4))
        if r == 4:
            return int(sum(remaining) == n and all(
                remaining[j] <= caps[j] and sum(remaining[:j+1]) <= ends[j]
                for j in range(4)))
        def fill(j, left, row):
            if j == 4:
                return rows(r+1, row, tuple(u+x for u, x in zip(used, row)))
            lo = max(0, left-sum(caps[j+1:]))
            hi = min(left, caps[j], ends[j]-(n-left))
            return sum(fill(j+1, left-x, row+(x,)) for x in range(lo, hi+1))
        return fill(0, n, ())
    return rows(0, (), (0,)*4)

def pieri_pair(lam, mu, nu):
    # Count common upper horizontal strips over A and nu at adjacent sizes.
    T = mu[1]
    A = tuple(x+T for x in lam)
    low = tuple(map(max, A, nu))
    extra = sum(A)+T-sum(low)
    caps = [extra] + [min(A[i-1], nu[i-1])-low[i] for i in range(1, 5)]
    ways = [1] + [0]*extra
    for cap in caps:
        ways = [sum(ways[max(0, s-cap):s+1]) for s in range(extra+1)]
    return ways[extra], ways[extra-1]

checks = 0
hits = Counter()
for gaps in product((0, 1), repeat=4):
    k = sum(gaps)
    for t in range(1, 5):
        for m in range(1, t+1):
            for M in range(1, 4):
                parts = triple(gaps, M*t, M*m)
                direct = lr(*parts)
                p, q = pieri_pair(*parts)
                predicted = comb(M*m+k-1, k-1) if k else 0
                assert direct == p-q == predicted, (gaps, t, m, M, direct, p, q, predicted)
                checks += 1
                if M == 1 and direct == 3:
                    hits[m, k] += 1
print("Exact LR / Pieri / formula agreements:", checks)
print("Base-three parameter counts by (m,k):", sorted(hits.items()))

for gaps, m in [((1,0,1,0), 2), ((1,0,1,1), 1), ((1,1,1,1), 1)]:
    t = 3
    pairs = [pieri_pair(*triple(gaps, M*t, M*m)) for M in range(1, 7)]
    print("gaps,t,m:", gaps, t, m, "triple:", triple(gaps, t, m))
    print("Pieri pairs M=1..6:", pairs, "LR:", [p-q for p,q in pairs])
```
