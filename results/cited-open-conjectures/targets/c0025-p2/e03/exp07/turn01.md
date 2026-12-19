```python
from fractions import Fraction as F
from math import comb, factorial

target = F(89, 325)

def terms(k):
    n = 3*k
    return [(j, 1 if j <= n-2 else 2*(j % 2))
            for j in range(n//2 + 1, n)
            if j % 3 and (j % 2 or j > 2*k)]

# Count marked 7-cycles in A_15, then subtract unordered pairs.
order = factorial(15)//2
marked = comb(15, 7)*factorial(6)*(factorial(8)//2)
pairs = comb(15, 7)*comb(8, 7)*factorial(6)**2//2
extra = F(marked - pairs, order)
print("7-cycle expectation, pair probability, union:",
      F(marked, order), F(pairs, order), extra)

bounds = {}
for k in range(2, 20):
    bounds[k] = sum((F(w, j) for j, w in terms(k)), F(0))
    if k == 5:
        bounds[k] += extra
    print("k, sieve bound:", k, bounds[k])
minimum = min(bounds.values())
print("minimum, minimizers, excess:", minimum,
      [k for k in bounds if bounds[k] == minimum], minimum - target)

# Tail certificate: round j up to 2k or 3k in the two intervals.
# Increasing k by 12 adds 2 eligible lengths in the first interval
# and 8 in the second, with the same parity correction at 3k-1.
def counts(k):
    t = terms(k)
    return sum(w for j, w in t if j <= 2*k), sum(w for j, w in t if j > 2*k)

tail = {}
for k in range(20, 32):
    a, b = counts(k)
    assert counts(k + 12) == (a + 2, b + 8)
    tail[k] = F(3*a + 2*b, 6*k)
    print("tail base k,a,b,coarse bound:", k, a, b, tail[k])
print("tail base minimum:", min((v, k) for k, v in tail.items()))
print("coarse-bound limit along each residue:", F(3*2 + 2*8, 6*12))
```
