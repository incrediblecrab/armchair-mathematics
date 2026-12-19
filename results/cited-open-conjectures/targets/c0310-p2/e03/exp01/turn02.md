```python
from fractions import Fraction
from itertools import permutations
from math import comb, exp, factorial, gcd, log
from time import monotonic

start = monotonic()
elo = sum((Fraction(1, factorial(j)) for j in range(26)), Fraction())
ehi = elo + Fraction(2, factorial(26))
def degree(N):
    if N == 1:
        return 0
    k = int(3*log(N))
    assert ehi**k < N**3 < elo**(k+1)
    return k

Ns = set(range(1, 513)) | {768, 1024, 2048, 4096, 8192, 16384}
jumps = []
for m in range(19, 30):
    n = int(exp(m/3))
    assert degree(n) == m-1 and degree(n+1) == m
    jumps.append((n, n+1))
    Ns.update((n, n+1))

# G_n(u) = product_{j=1}^n (j+u).
# Exactly f_n(t) = (1-t)^n G_n((n+1)t/(1-t)).
# Unlike the Newton calculation, G_n can be updated across the whole scan.
K = degree(max(Ns))
def advance(g, j):
    for q in range(min(j, len(g)-1), 0, -1):
        g[q] = j*g[q] + g[q-1]
    g[0] *= j

def rows_at(N, k, g):
    scale = gcd(*g[:k+1])
    v = [x//scale for x in g[:k+1]]
    rows = []
    for n in range(N, N+5):
        w = [v[q]*(n+1)**q for q in range(k+1)]
        rows.append([sum((-1)**(h-q)*comb(n-q, h-q)*w[q]
                         for q in range(h+1)) for h in range(k+1)])
        advance(v, n+1)
    return scale, rows

def coeff(a, b, c, k):
    return sum(c[k-d]*sum(a[h]*b[d-h] for h in range(d+1))
               for d in range(k+1))

perms = [(p, sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3)) % 2)
         for p in permutations(range(3))]
g = [1] + [0]*K
last = 0
scores = {}
known = {2: (11301648, 11188368),
         4: (37914872429472, 37796624875968),
         8: (5154137100562839460700940288, 5150647646915700790605279744)}
for N in sorted(Ns):
    for j in range(last+1, N+1):
        advance(g, j)
    last = N
    k = degree(N)
    scale, rows = rows_at(N, k, g)
    eo = [0, 0]
    for p, parity in perms:
        eo[parity] += coeff(*(rows[i+p[i]] for i in range(3)), k)
    E, O = eo  # Both divided by the same positive integer scale**3.
    if N in known:
        assert (E*scale**3, O*scale**3) == known[N]
    assert O > 0
    s = scores[N] = Fraction(N**3*(E-O), O)
    if N == 1024:
        assert (10**9*s)//1 == 662869817
    if N >= 512 and N & (N-1) == 0:
        print("N,k,floor(1e9*s),floor(1e6*N*(2/3-s)):",
              N, k, (10**9*s)//1, (10**6*N*(Fraction(2,3)-s))//1, flush=True)
    if s <= 0:
        import sys
        sys.set_int_max_str_digits(0)
        print("I,J,exponents,exact coefficient:",
              (0,1,2), (N,N+1,N+2), (k,3*N+6-k), (E-O)*scale**3, flush=True)
        if s < 0:
            break

order = sorted(scores)
print("tested, positive, zero, negative, strictly below 2/3:", len(order),
      sum(s > 0 for s in scores.values()), sum(s == 0 for s in scores.values()),
      sum(s < 0 for s in scores.values()), sum(3*s < 2 for s in scores.values()))
print("non-increasing sampled steps:",
      [(p,q) for p,q in zip(order, order[1:]) if scores[p] >= scores[q]])
print("degree jumps tested (N before, N after):",
      [(p,q) for p,q in jumps if q in scores])
print("seconds:", round(monotonic()-start, 2))
```
