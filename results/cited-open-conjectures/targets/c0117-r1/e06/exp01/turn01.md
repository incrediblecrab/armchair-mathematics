```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb

def cumulative(S):
    # Gessel's determinant in exponential generating function coordinates:
    # [x^t/t!] I_d(2x) = binom(t,(t-d)/2) on the appropriate parity.
    T = 2*S
    choose = [[comb(t, i) for i in range(t+1)] for t in range(T+1)]

    @lru_cache(None)
    def product(ds):
        d = ds[-1]
        a = [0]*(T+1)
        if len(ds) == 1:
            for t in range(d, T+1, 2):
                a[t] = choose[t][(t-d)//2]
        else:
            prev = product(ds[:-1])
            entry = product((d,))
            start = sum(ds)
            for t in range(start, T+1, 2):
                a[t] = sum(choose[t][i]*entry[i]*prev[t-i]
                           for i in range(d, t-start+d+1, 2))
        return a

    U = [[int(s == 0) for s in range(S+1)]]
    for k in range(1, 5):
        terms = Counter()
        for p in permutations(range(k)):
            inv = sum(p[i] > p[j] for i in range(k) for j in range(i+1, k))
            terms[tuple(sorted(abs(i-p[i]) for i in range(k)))] += (-1)**inv
        terms = [(c, product(ds)) for ds, c in terms.items() if c]
        row = []
        for s in range(S+1):
            v, r = divmod(sum(c*a[2*s] for c, a in terms), choose[2*s][s])
            assert r == 0
            row.append(v)
        U.append(row)
    assert all(U[1][s] == 1 and U[2][s] == comb(2*s, s)//(s+1)
               for s in range(S+1))
    assert [U[k][7]-U[k-1][7] for k in range(1, 5)] == [1, 428, 2332, 1821]
    return U

def H(a, s):
    return a[s-1]*a[s+1] - a[s]**2

def cross(a, b, s):
    return a[s-1]*b[s+1] + b[s-1]*a[s+1] - 2*a[s]*b[s]

S = 96
while True:
    U = cumulative(S)
    witnesses = {}
    for k in (2, 3, 4):
        a, b = U[k], U[k-1]
        L = k*k*(k-1)**2
        for s in range(1, S-1):
            v = H(a, s)
            e = v-cross(a, b, s)
            f = H(a, s+1)-L*v
            if v > 0 and min(e, f) >= 0:
                witnesses[k] = (s, v, e, f)
                break
    if len(witnesses) < 3:
        S *= 2
        continue
    threshold = max(w[0] for w in witnesses.values())
    P = [[0] + [U[k][s]-U[k-1][s] for k in range(1, 5)]
         for s in range(S+1)]

    def g(s, j):
        return P[s][5-j]-P[s][4-j]

    bounds = []
    for m in range(2, threshold):
        K = sum(j*j*abs(g(m-1, j)) + abs(g(m, j)) for j in (1, 2, 3))
        b = next((i for i in range(m, S)
                  if U[4][i+1] >= 9*U[4][i] and 8*U[4][i] >= K*9**i), None)
        if b is None:
            break
        bounds.append((m, K, b))
    if len(bounds) == threshold-2:
        break
    S *= 2

print("k: (first witness h, H_h(A), H_h(A)-C_h, H_{h+1}(A)-L*H_h(A))")
for k, w in witnesses.items():
    print(k, w)
print("common threshold:", threshold)
print("(m, K_m, least admissible b >= m):")
for row in bounds:
    print(*row)

signs = Counter()
zeros = []
smallest_positive = None
negative = None
strict_tails = 0
for m, K, b in bounds:
    strict_tails += (U[4][b+1]-U[4][b] > K*9**b)
    for n in range(m, b):
        left = [P[m-1][j]*P[n+1][5-j] for j in range(1, 5)]
        right = [P[m][j]*P[n][5-j] for j in range(1, 5)]
        D = sum(left)-sum(right)
        expanded = sum(g(m-1, j)*U[j][n+1]-g(m, j)*U[j][n]
                       for j in range(1, 5))
        assert D == expanded
        assert abs(D-(U[4][n+1]-U[4][n])) <= K*9**n
        signs[(D > 0)-(D < 0)] += 1
        if D == 0:
            zeros.append((m, n))
        elif D > 0:
            item = (D, m, n)
            smallest_positive = item if smallest_positive is None else min(smallest_positive, item)
        elif negative is None:
            negative = (m, n, 5, left, right, D)
print("finite signs:", dict(signs), "zeros:", zeros)
print("least positive (D,m,n):", smallest_positive, "counterexample:", negative)
print("strict small-m tails:", strict_tails, "of", len(bounds))
```
