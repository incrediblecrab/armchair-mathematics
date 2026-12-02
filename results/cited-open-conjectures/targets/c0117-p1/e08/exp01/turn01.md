```python
from bisect import bisect_left
from collections import defaultdict
from itertools import permutations
from math import comb, factorial
import sys

sys.set_int_max_str_digits(0)

def determinant_terms(k):
    # Keys (j,a) stand for z^(-a) (I_1/I_0)^j; the I's have argument 2z.
    entry = [{(0, 0): 1}, {(1, 0): 1}]
    for h in range(1, k - 1):
        e = defaultdict(int, entry[h - 1])
        for (j, a), v in entry[h].items():
            e[j, a + 1] -= h * v
        entry.append({t: v for t, v in e.items() if v})
    dp = [defaultdict(int) for _ in range(1 << k)]
    dp[0][0, 0] = 1
    for mask in range((1 << k) - 1):
        row = mask.bit_count()
        for col in range(k):
            if mask & (1 << col):
                continue
            sign = (-1) ** ((mask >> (col + 1)).bit_count())
            out = dp[mask | (1 << col)]
            for (j, a), v in dp[mask].items():
                if v:
                    for (l, b), w in entry[abs(row - col)].items():
                        out[j + l, a + b] += sign * v * w
    terms = []
    for (j, a), v in dp[-1].items():
        if v:
            assert (a - j) % 2 == 0
            terms.append((j, (a - j) // 2, v))
    return terms

def cumulative(k):
    terms = determinant_terms(k)
    low = min(0, min(b for j, b, v in terms))
    top = max(0, max(b + j for j, b, v in terms))
    lead = max(b for j, b, v in terms)
    # F=I_0(2 sqrt(r)), G=F', rG'=F-G.
    # h[t][j] = t!(t+j)! [r^t] F^(k-j) G^j.
    h = {0: [factorial(j) for j in range(k + 1)]}
    last = first = 0
    n = 0
    while True:
        while last < n + lead:
            old = h[last]
            last += 1
            new = [k * old[1]]
            for j in range(1, k + 1):
                num = (k - j) * last * old[j + 1] if j < k else 0
                q, rem = divmod(num, last + j)
                assert rem == 0
                new.append(j * new[-1] + q)
            h[last] = new
        while first < n + low:
            del h[first]
            first += 1
        # Common factorial denominator for the determinant coefficient.
        f = [1] * (top - low + 1)
        for t in range(top - 1, low - 1, -1):
            f[t - low] = f[t + 1 - low] * (n + t + 1)
        num = sum(v * f[b - low] * f[b + j - low] * h[n + b][j]
                  for j, b, v in terms if n + b >= 0)
        value, rem = divmod(num, f[-low] ** 2)
        assert rem == 0 and value > 0
        yield value
        n += 1

streams = [cumulative(k) for k in range(2, 10)]
C, p = [], []

def ensure(s):
    while len(C) <= s:
        n = len(C)
        row = [int(n == 0), 1] + [next(g) for g in streams]
        assert all(a <= b for a, b in zip(row, row[1:]))
        C.append(row)
        p.append([int(n == 0)] + [row[k] - row[k - 1] for k in range(1, 10)])

ensure(8)
for s in range(1, 9):
    direct = [0] * 10
    for perm in permutations(range(s)):
        tails = []
        for x in perm:
            i = bisect_left(tails, x)
            if i == len(tails):
                tails.append(x)
            else:
                tails[i] = x
        direct[len(tails)] += 1
    assert direct == p[s]

def H(s, k):
    return C[s - 1][k] * C[s + 1][k] - C[s][k] ** 2

def B(s, k):
    return (C[s - 1][k] * C[s + 1][k - 1]
            + C[s - 1][k - 1] * C[s + 1][k])

cut = {1: 1}
print("k, first joint certificate s, first actual log-convex center of entire tail,"
      " floor(1000 H/B), floor(1000 Hnext/(R H))", flush=True)
for k in range(2, 10):
    R = (k * (k - 1)) ** 2
    for s in range(1, 4097):
        ensure(s + 2)
        h, b, h1 = H(s, k), B(s, k), H(s + 1, k)
        if h >= b and h1 >= R * h:
            cut[k] = s
            bad = [u for u in range(1, s)
                   if p[u - 1][k] * p[u + 1][k] < p[u][k] ** 2]
            print(k, s, 1 + max(bad, default=0), 1000*h//b, 1000*h1//(R*h),
                  flush=True)
            break
    else:
        raise RuntimeError(("no Hankel certificate within search", k))

print("d,T,N, floor(1000 gain/L), floor(1000 Cnext/(rho C)),"
      " strip_count, exterior_or_top_ties, interior_ties, least_positive_(D,m,n)",
      flush=True)
for d in range(4, 11):
    K = d - 1
    T = max(cut[k] for k in range(1, K + 1))
    rho = (K - 1) ** 2
    for N in range(1, 8193):
        ensure(N + 1)
        gain = C[N + 1][K] - C[N][K]
        L = C[N + 1][K - 1] + sum(p[T][i] * C[N][d - i]
                                    for i in range(2, K + 1))
        if gain >= L and C[N + 1][K] >= rho * C[N][K]:
            break
    else:
        raise RuntimeError(("no strip certificate within search", d, T))

    # Visit each fixed S consecutively, reusing A(m) as the next A(m-1).
    count = boundary = interior = 0
    least = None
    def A(t, S):
        a, b = p[t], p[S - t]
        return sum(a[i] * b[d - i] for i in range(1, K + 1))
    for S in range(4, T + N):
        lo, hi = max(2, S - N + 1), min(T, S // 2)
        if lo > hi:
            continue
        left = A(lo - 1, S)
        for m in range(lo, hi + 1):
            n = S - m
            right = A(m, S)
            D = left - right
            count += 1
            if D < 0:
                print("COUNTEREXAMPLE (m,n,d,left,right,D):",
                      m, n, d, left, right, D, flush=True)
                sys.exit(0)
            if D == 0:
                if d >= S:
                    boundary += 1
                else:
                    interior += 1
            elif least is None or D < least[0]:
                least = (D, m, n)
            left = right
    assert count == sum(max(0, N - m) for m in range(2, T + 1))
    print(d, T, N, 1000*gain//L, 1000*C[N+1][K]//(rho*C[N][K]),
          count, boundary, interior, least, flush=True)

assert all(row[2] == comb(2*n, n)//(n+1) for n, row in enumerate(C))
print("Completed all seven degrees; largest exact row:", len(C) - 1)
```
