```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random

@lru_cache(None)
def four_box(n, widths):
    # Coefficient of z^n in the product of four finite geometric series.
    shifts = [w + 1 for w in widths if w < n]
    ans = comb(n + 3, 3)
    for j in range(1, len(shifts) + 1):
        for subset in combinations(shifts, j):
            d = n - sum(subset)
            if d >= 0:
                ans += (-1)**j * comb(d + 3, 3)
    return ans

def H(params, M, cap=None):
    a,b,c,o,p,q,r,s = (M*x for x in params)
    ans = 0
    for k in range(p + 1):
        for u in range(min(a-o, p-k) + 1):
            # Row 3 is (u,v,w,0). Row 5 is fixed once row 4 is known.
            elo, ehi = max(0, q-k-u), p-k-u
            for v in range(max(0, a-u-r), min(a-u, a-o+k-u, 2*k, q+k) + 1):
                w = a-u-v
                glo = max(0, s-w)
                # Independent inclusive bounds on the four row-4 entries:
                # [elo,ehi], [0,fhi], [glo,r-w], [0,hhi].
                fhi, hhi = min(q+k-v, 2*k+u-v), min(s,w)
                widths = (ehi-elo, fhi, r-w-glo, hhi)
                n = b-elo-glo
                n = min(n, sum(widths)-n)  # Complement all four coordinates.
                if n >= 0 and min(widths) >= 0:
                    ans += four_box(n, tuple(sorted(min(W,n) for W in widths)))
                    if cap is not None and ans >= cap:
                        return cap
    return ans

def partitions(x,t):
    a,b,c,o,p,q,r,s = x
    S = a+b+c
    return ((t+S-o,S-o,b+c,c,0), (t+p,t+q,r,s),
            (2*t+S-o,t+S-o,S,b+c,c))

def direct(x,t,M=1):
    # Independent LR word enumeration on actual skew cells.
    lam,mu,nu = partitions(x,t)
    cells = [(i,j) for i in range(5) for j in range(M*nu[i],M*lam[i],-1)]
    target = [M*y for y in mu]
    used, board = [0]*4, {}
    def go(n):
        if n == len(cells):
            return 1
        i,j = cells[n]
        lo,hi = board.get((i-1,j),-1)+1, board.get((i,j+1),3)
        count = 0
        for z in range(lo,hi+1):
            if used[z] == target[z] or (z and used[z] == used[z-1]):
                continue
            used[z] += 1
            board[i,j] = z
            count += go(n+1)
            del board[i,j]
            used[z] -= 1
        return count
    return go(0)

def tails(S):
    contents = [(p,q,r,S-p-q-r)
                for p in range(S+1) for q in range(min(p,S-p)+1)
                for r in range((S-p-q+1)//2, S-p-q+1)]
    for a in range(1,S-1):
        for b in range(1,S-a):
            for o in range(a+1):
                for p,q,r,s in contents:
                    yield (a,b,S-a-b,o,p,q,r,s)

rng = Random(538197)
small = list(tails(3)) + list(tails(4)) + list(tails(5))
for x in rng.sample(small, 40):
    S = sum(x[:3])
    for t,M in ((2*S,1),(2*S+1,1),(2*S,2)):
        assert H(x,M) == direct(x,t,M), (x,t,M)
near = (1,1,1,1,1,1,1,0)
near_values = tuple(H(near,M) for M in range(7))
assert near_values == tuple(comb(M+3,3) for M in range(7))
print("Independent word checks: 120; cubic control H(0..6):", near_values, flush=True)

laws = {tuple(2*M+1 for M in range(7)): "linear",
        tuple(comb(M+2,2) for M in range(7)): "quadratic"}
totals, interactive, examples = Counter(), Counter(), {}
for S in range(3,13):
    row = Counter()
    for x in tails(S):
        row["tested"] += 1
        if H(x,1,cap=4) != 3:
            continue
        vals = (1,3) + tuple(H(x,M) for M in range(2,7))
        law = laws.get(vals)
        if law is None:
            print("EXCEPTION", x, "t", 2*S, "partitions", partitions(x,2*S),
                  "H(0..6)", vals, flush=True)
            raise SystemExit
        row[law] += 1
        active = x[3] > 0 and x[7] > 0
        if active:
            interactive[law] += 1
        examples.setdefault((law,active), (x,2*S,partitions(x,2*S),vals))
    totals.update(row)
    print("S", S, dict(row), flush=True)
print("TOTAL", dict(totals), "hits with o,r,s positive", dict(interactive))
for key,val in sorted(examples.items()):
    print("WITNESS", key, val)
```
