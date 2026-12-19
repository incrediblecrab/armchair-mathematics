```python
from math import comb
from itertools import accumulate
from functools import cache

P, Q, K = 40, 40, 32
N = max(P, Q) + 3*K
C = [[comb(b, i) for i in range(b+1)] for b in range(N+1)]
L = [list(accumulate(row)) for row in C]

@cache
def benchmark(p, q, h):
    # Even-slack product count. An odd spare coordinate doubles this count.
    return max(L[p+2*i][i] * L[q+2*(h-i)][h-i] for i in range(h+1))

def direct(p, q, s, k, d, a):
    m = q+2*k
    return sum(C[d][j] * L[m-d][min(m-d, k-j)] *
               (L[s][min(s, max(0, j+a-d))] if j < a else L[p+s][s])
               for j in range(min(k, d)+1))

# Check the counting convention, including self-pairs, directly on the cube.
p, q, s, k, d, a = 2, 2, 1, 2, 2, 2
n = p+s+q+2*k
family = []
for f in range(1 << n):
    x, y = f % (1 << (p+s)), f >> (p+s)
    j = (y % (1 << d)).bit_count()
    if y.bit_count() > k:
        continue
    if j < a:
        ok = x % (1 << p) == (1 << p)-1 and p+s-x.bit_count() <= min(s, max(0, j+a-d))
    else:
        ok = x.bit_count() >= p
    if ok:
        family.append(f)
print("cube check (n, size, min intersection, min jointly omitted, best product):",
      n, len(family), min((f & g).bit_count() for f in family for g in family),
      min(n-(f | g).bit_count() for f in family for g in family),
      benchmark(p, q, k+s//2) << (s%2))
assert len(family) == direct(p, q, s, k, d, a) == 35

best = {}
tested = groups = equal_groups = winning_groups = 0

def record(key, v, b, par):
    old = best.get(key)
    if old is None or v*old[1] > old[0]*b:
        best[key] = (v, b, par)

for q in range(2, Q+1):
    for k in range(2, K+1):
        m = q+2*k
        tails = {}
        for d in range(2, 2*k-1):
            # T[r] counts capped Y-traces with at least r selector points.
            top = min(d, k)
            t = [0]*(top+2)
            for j in range(top, -1, -1):
                t[j] = t[j+1] + C[d][j]*L[m-d][min(m-d, k-j)]
            assert t[0] == L[m][k]
            tails[d] = t
        for s in (*range(1, k, 2), *range(2, k, 2)):
            profiles = []
            for a in range(s+1, k+1):
                for d in range(a, 2*a-s):
                    t = tails[d]
                    # Add each star omission layer when j reaches d-a+i.
                    base = t[0] + sum(C[s][i]*t[d-a+i] for i in range(1, s+1))
                    profiles.append((base, t[a], d, a))
            for p in range(max(2, s), P+1):
                gain = L[p+s][s] - (1 << s)
                v, d, a = max((base + gain*high, d, a) for base, high, d, a in profiles)
                b = benchmark(p, q, k+s//2) << (s%2)
                par = (p, q, s, k, d, a)
                tested += len(profiles)
                groups += 1
                equal_groups += v == b
                if v > b:
                    winning_groups += 1
                    if winning_groups == 1:
                        assert direct(*par) == v
                        print("FIRST STRICT WIN", par, "size", v, "product", b, flush=True)
                for key in ("all", "odd" if s%2 else "even", s):
                    record(key, v, b, par)

print("range: p,q=2..40; k=2..32; all feasible s,d,a")
print("tuples, (p,q,s,k) groups, groups tying, groups winning:",
      tested, groups, equal_groups, winning_groups)
print("best ratios: (size, optimal product size, (p,q,s,k,d,a))")
for key in ("all", "odd", "even", 1, 2, 3, 5, 9, 15, 23, 31):
    v, b, par = best[key]
    assert direct(*par) == v
    print(key, (v, b, par))
```
