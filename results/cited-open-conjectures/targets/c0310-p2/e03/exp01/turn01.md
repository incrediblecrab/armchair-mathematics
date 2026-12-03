```python
from fractions import Fraction
from itertools import permutations
from math import factorial, lcm, log
from time import monotonic

start = monotonic()
Ns = sorted(set(range(1, 97)) | {128, 192, 256, 384, 512, 768, 1024})
elo = sum((Fraction(1, factorial(j)) for j in range(26)), Fraction())
ehi = elo + Fraction(2, factorial(26))

def degree(N):
    if N == 1:
        return 0
    k = int(3 * log(N))
    assert ehi**k < N**3 < elo**(k+1)
    return k

def exact_div(x, y):
    q, r = divmod(x, y)
    assert r == 0
    return q

def moment(n, k):
    L = lcm(*range(1, n+1))
    p = [0] * (k+1)
    for j in range(1, n+1):
        u = (n+1-j) * (L//j)
        v = 1
        for d in range(1, k+1):
            v *= u
            p[d] += v
    # e[d] is L**d times [t**d](f_n/n!).
    e = [1]
    for d in range(1, k+1):
        e.append(exact_div(sum((1 if h % 2 else -1) * p[h] * e[d-h]
                               for h in range(1, d+1)), d))
    fact = factorial(n)
    a = [exact_div(fact * x, L**d) for d, x in enumerate(e)]

    # Independent extraction directly from (8.1), in Z[t]/(t**(k+1)).
    b = [1] + [0]*k
    for h in range(1, n+1):
        for d in range(min(k,h), 0, -1):
            b[d] = (n+1-h)*b[d] + h*b[d-1]
        b[0] *= n+1-h
    assert a == b
    return a

def triple(a, b, c, k):
    return sum(c[k-d] * sum(a[h]*b[d-h] for h in range(d+1))
               for d in range(k+1))

need = {}
for N in Ns:
    for n in range(N, N+5):
        need[n] = max(need.get(n, 0), degree(N))
rows = {}
scores = {}
below = equal = above = 0
print("N k floor(10^9 * N^3 * (E-O)/O)", flush=True)
for N in Ns:
    k = degree(N)
    for n in range(N, N+5):
        if n not in rows:
            rows[n] = moment(n, need[n])
    sums = [0, 0]
    for perm in permutations(range(3)):
        parity = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3)) % 2
        a, b, c = [rows[N+i+perm[i]] for i in range(3)]
        sums[parity] += triple(a, b, c, k)
    E, O = sums
    assert O > 0
    delta = E-O
    scores[N] = s = Fraction(N**3*delta, O)
    below += 3*s < 2
    equal += 3*s == 2
    above += 3*s > 2
    if N in {1, 2, 4, 8, 16, 32, 64, 96} or N > 96 or delta <= 0:
        print(N, k, (10**9*s).__floor__(), flush=True)
    if N in {2, 4, 8}:
        print("exact N,k,E,O,E-O:", N, k, E, O, delta)
    if delta < 0:
        import sys
        sys.set_int_max_str_digits(0)
        print("NEGATIVE: I =", (0,1,2), "J =", (N,N+1,N+2),
              "a,b exponents =", (k, 3*N+6-k), "coefficient =", delta, flush=True)
        break

print("tested, positive, zero, negative:", len(scores),
      sum(s > 0 for s in scores.values()), sum(s == 0 for s in scores.values()),
      sum(s < 0 for s in scores.values()))
print("below/equal/above 2/3:", below, equal, above)
print("min/max scaled margin at N:", min(scores, key=scores.get), max(scores, key=scores.get))
print("non-increasing steps in increasing tested N:",
      [(p, q) for p,q in zip(scores, list(scores)[1:]) if scores[q] <= scores[p]])
print("seconds:", round(monotonic()-start, 2))
```
