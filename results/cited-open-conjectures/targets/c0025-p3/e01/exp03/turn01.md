```python
from fractions import Fraction as F
from functools import cache
from math import gcd, prod

N = 36
divs = [tuple(d for d in range(1, j + 1) if j % d == 0) for j in range(N + 1)]
mu = [0, 1]
for j in range(2, N + 1):
    mu.append(-sum(mu[d] for d in divs[j] if d < j))

def phi(r):
    return sum(gcd(i, r) == 1 for i in range(1, r + 1))

@cache
def norm_sum(q, d, j, r):
    # Sum chi(norm(root))**j over degree-d nonzero-root irreducibles,
    # for any multiplicative character chi of order r.
    v = sum(mu[l] * (q**(d // l) - 1) for l in divs[d] if j*l % r == 0)
    assert v % d == 0
    return v // d

def exp_series(log_derivative):
    # Input coefficient j of x F'(x)/F(x); return coefficients of F(x).
    a = [F(1)]
    for h in range(1, len(log_derivative)):
        a.append(sum((log_derivative[j] * a[h-j] for j in range(1, h+1)
                      if log_derivative[j] and a[h-j]), F(0)) / h)
    return a

@cache
def extend(mask, d, h):
    cap = (1 << (N//2 + 1)) - 1
    for _ in range(min(h, N//2 // d)):
        mask = (mask | (mask << d)) & cap
    return mask

def all_grassmann_q4(r):
    q = 4
    states = [{1: F(1)}] + [{} for _ in range(N)]
    for d in range(1, N + 1):
        H = exp_series([0] + [
            F(norm_sum(q, d, j, r), q**(d*j)-1)
            for j in range(1, N//d + 1)
        ])
        nxt = [row.copy() for row in states]
        for h, w in enumerate(H[1:], 1):
            if not w:
                continue
            for i in range(N - d*h + 1):
                dest = nxt[i+d*h]
                for mask, a in states[i].items():
                    b = extend(mask, d, h)
                    dest[b] = dest.get(b, 0) + a*w
        states = nxt
    for n in range(1, N+1):
        assert sum(states[n].values()) == int(r == 1)
    return states

def planes(q):
    ans = [F(0) for _ in range(N+1)]
    for r in range(1, N+1):
        if (q-1) % r:
            continue
        # First exclude all linear and quadratic factors. The logarithmic
        # derivative of the remaining product sums the degree >= 3 terms.
        L = [0] + [
            F(sum(d * norm_sum(q, d, j//d, r) for d in divs[j] if d >= 3),
              q**j - 1)
            for j in range(1, N+1)
        ]
        a = exp_series(L)
        # Allow one linear factor of multiplicity one. Its character sum
        # divided by q-1 is 1 for the trivial character and 0 otherwise.
        for n in range(3, N+1):
            ans[n] += phi(r) * (a[n] + (a[n-1] if r == 1 else 0))
    return ans

@cache
def psl_order(n, q):
    return prod(q**n - q**i for i in range(n)) // ((q-1)*gcd(n, q-1))

results = {}
def record(n, q, k, v):
    assert (n, q, k) not in results and 0 < v < 1
    assert psl_order(n, q) % v.denominator == 0
    results[n, q, k] = v

s1, s3 = all_grassmann_q4(1), all_grassmann_q4(3)
for n in range(3, N+1):
    ks = range(1, n//2 + 1) if n % 3 == 0 else (2,)
    for k in ks:
        v = sum(a for mask, a in s1[n].items() if not (mask >> k & 1))
        v += 2*sum(a for mask, a in s3[n].items() if not (mask >> k & 1))
        record(n, 4, k, v)

assert results[3, 4, 1] == F(2, 7)
for n in (3, 6):
    for k in range(1, n//2 + 1):
        v = results[n, 4, k]
        order = psl_order(n, 4)
        print("target (n,q,k), derangements, order, delta:",
              (n, 4, k), int(order*v), order, v, flush=True)

for e in range(1, 13):
    q = 2**e
    if q != 4:
        a = planes(q)
        for n in range(3, N+1):
            record(n, q, 2, a[n])
    def plane(n):
        return results[n, q, 1 if (n, q) == (3, 4) else 2]
    n0 = min(range(3, N+1), key=plane)
    n1 = min(range(4, N+1), key=plane)
    print("q, plane minimum (n,delta), minimum excluding n=3:",
          q, (n0, str(plane(n0))), (n1, str(plane(n1))), flush=True)

for n in range(3, N+1, 3):
    ks = range(1, n//2 + 1)
    k = min(ks, key=lambda k: results[n, 4, k])
    v = results[n, 4, k]
    print("q=4 n, minimizing k, floor(10^6 * minimum):", n, k, (10**6*v)//1)

cut = F(89, 325)
best = min(results.values())
print("distinct actions (dual seed once):", len(results))
print("global minimum, locations, gap:", best,
      [t for t, v in results.items() if v == best], best-cut)
print("below bound:", [(t, str(v)) for t, v in results.items()
                        if 325*v.numerator < 89*v.denominator])
```
