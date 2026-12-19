```python
from math import comb, factorial, gcd, isqrt
from itertools import permutations
from bisect import bisect_left

lo, N = 151, 512
# First excluded h=k-1 is max(64, ceil(sqrt(15*n))).
def last_k(n):
    return min(n - 1, max(64, 1 + isqrt(15*n - 1)))

J = max(last_k(n) for n in range(lo, N + 1)) + 1
L = N + J - 1  # Each Toda step consumes one extra input coefficient.
fac = [factorial(n) for n in range(L + 1)]
W, V = [], []
c = [1]
for n in range(L + 1):
    W.append([x*x for x in c])
    V.append([(c[i] - (c[i-1] if i else 0))**2 for i in range(n//2 + 1)])
    c = [1] + [a+b for a, b in zip(c, c[1:])] + [1]

# A[j][n] = (n!)^2 [z^n] F_j. Radial Toda (2.47) gives
# F_{j+1} F_{j-1} = F_j (z F'_j)' - z (F'_j)^2.
# Pairing terms i and n+1-i on the right gives the weights V[n].
A = [[1] + [0]*L, [1]*(L+1)]
for j in range(1, J):
    prev, cur = A[-2:]
    nxt = fac[:j+2]  # All permutations qualify when n <= j+1.
    for n in range(j+2, len(cur)-1):
        rhs = sum(w*cur[i]*cur[n+1-i] for i, w in enumerate(V[n]))
        lhs_known = sum(W[n][i]*prev[i]*nxt[n-i] for i in range(1, n+1))
        v = rhs - lhs_known
        assert cur[n] < v <= fac[n], (j+1, n)
        nxt.append(v)
    A.append(nxt)
assert len(A[J]) == N + 1
assert all(A[2][n] == comb(2*n, n)//(n+1) for n in range(N+1))

for n in range(1, 9):
    raw = [0]*(n+1)
    for p in permutations(range(n)):
        tails = []
        for x in p:
            i = bisect_left(tails, x)
            if i == len(tails):
                tails.append(x)
            else:
                tails[i] = x
        raw[len(tails)] += 1
    assert raw[1:] == [A[j][n]-A[j-1][n] for j in range(1, n+1)]

tested = zero = neg = 0
sides = [0, 0, 0]  # k below, at, above 2 sqrt(n)
rows = []
best = None
ties = []
for n in range(lo, N+1):
    rb = None
    for k in range(2, n):
        if k-1 >= 64 and (k-1)**2 >= 15*n:
            continue
        a, b, c, d = (A[j][n] for j in range(k-2, k+2))
        left, mid, right = b-a, c-b, d-c
        assert min(left, mid, right) > 0
        den = mid*mid
        G = den - left*right
        tested += 1
        sides[1 + (k*k > 4*n) - (k*k < 4*n)] += 1
        zero += G == 0
        neg += G < 0
        if G < 0 and neg == 1:
            print("negative candidate:", n, k, "A:", (a,b,c,d),
                  "P:", (left,mid,right), "G:", G, flush=True)
        if rb is None or G*rb[1] < rb[0]*den:
            rb = (G, den, k)
        cmp = -1 if best is None else G*best[1] - best[0]*den
        if cmp < 0:
            best, ties = (G, den, n, k), [(n,k)]
        elif cmp == 0:
            ties.append((n,k))
    rows.append(rb)

assert tested == sum(last_k(n)-1 for n in range(lo, N+1))
G, D, n, k = best
q = gcd(G, D)
print("tested, zero, negative:", tested, zero, neg)
print("below/equal/above 2sqrt(n):", sides)
print("other interiors covered by Lemma 3.8:", sum(n-2 for n in range(lo,N+1))-tested)
print("minimizers:", ties)
print("minimum reduced numerator:", G//q)
print("minimum reduced denominator:", D//q)
print("floor(10^18 * minimum):", 10**18*G//D)
print("row minimum at largest tested k:", sum(r[2] == last_k(n) for n,r in enumerate(rows,lo)), "/", len(rows))
print("successive strict row-minimum decreases:", sum(b[0]*a[1] < a[0]*b[1] for a,b in zip(rows,rows[1:])), "/", len(rows)-1)
print("selected rows (n, minimizing k, floor(10^18*g)):",
      [(i, rows[i-lo][2], 10**18*rows[i-lo][0]//rows[i-lo][1]) for i in (151,256,384,512)])
```
