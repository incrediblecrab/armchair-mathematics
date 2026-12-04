```python
from math import factorial
from decimal import Decimal, getcontext
import sys

sys.set_int_max_str_digits(0)
getcontext().prec = 35
cases = [(m, 15*m*m + 1, 15*m + 1) for m in range(1, 7)]
degree = max(n + k for m, n, k in cases)
facts = [factorial(s) for s in range(degree + 1)]

# Store A[j,s] = (s!)^2 [z^s] F_j. Series multiplication then
# uses binomial(s,a)^2. In the Toda numerator, pairing (a,b)
# with (b,a), a+b=s+1, gives the squared binomial difference.
products, numerator = [], []
row = [1]
for s in range(degree + 1):
    products.append([v*v for v in row])
    numerator.append([(row[a] - (row[a-1] if a else 0))**2
                      for a in range(s//2 + 1)])
    row = [1] + [x+y for x, y in zip(row, row[1:])] + [1]

prev = [1] + [0]*degree
cur = [1]*(degree + 1)
masses = {m: {} for m, n, k in cases}
for j in range(1, max(k for m, n, k in cases) + 1):
    last = degree - j
    nxt = facts[:min(last, j+1) + 1]
    for s in range(len(nxt), last + 1):
        rhs = sum(w*cur[a]*cur[s+1-a] for a, w in enumerate(numerator[s]))
        correction = sum(products[s][a]*prev[a]*nxt[s-a] for a in range(1, s+1))
        nxt.append(rhs - correction)
    for m, n, k in cases:
        rank = j + 1
        if k-1 <= rank <= k+1:
            masses[m][rank] = nxt[n] - cur[n]
        if rank == k+1:
            L, M, R = (masses[m][i] for i in (k-1, k, k+1))
            delta = M*M - L*R
            assert L > 0 and M > 0 and (R > 0 if k < n else R == 0)
            print("m,n,k =", (m,n,k), "sign =", (delta > 0) - (delta < 0),
                  "abs(delta).bit_length =", abs(delta).bit_length(), flush=True)
            if m <= 2 or delta <= 0:
                print("  exact (L,M,R) =", (L,M,R), "exact delta =", delta, flush=True)
            if R:
                # An exact rational enclosure, independent of the logarithm.
                q = (10**9 * delta) // (L*R)
                scaled = Decimal(n).sqrt() * (Decimal(M*M) / Decimal(L*R)).ln()
                print("  floor(10^9 delta/(L*R)) =", q,
                      "sqrt(n)*C =", format(scaled, ".10f"), flush=True)
    prev, cur = cur, nxt
print("predicted scaled limit =", 2 / Decimal(11).sqrt())
```
