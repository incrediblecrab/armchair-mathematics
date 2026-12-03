```python
from functools import cache
from fractions import Fraction
from math import comb, factorial, prod

def exact_div(a, b):
    q, rem = divmod(a, b)
    assert rem == 0
    return q

# D[i] = i! d_i, where d_i is from (3.13).
D = [1]
for i in range(1, 139):
    D.append(i * D[-1] + (-1)**i)

@cache
def surrogate(n, j):
    r = n - j
    C = [1, n - 1]
    for m in range(2, r + 1):
        C.append((n - m) * C[-1] - (m - 1) * C[-2])
    s = exact_div(sum(comb(r, i) * D[i] * C[r-i]**2
                      for i in range(r + 1)), factorial(r))
    # Independent coefficient extraction from the definition before (3.14).
    assert s == sum((-1)**(r-a) * comb(n, a)**2 * factorial(a)
                    * comb(2*(n-a)-1, r-a) for a in range(r + 1))
    return s

def partitions(size, cap):
    if size == 0:
        yield ()
    else:
        for first in range(min(size, cap), 0, -1):
            for tail in partitions(size-first, first):
                yield (first,) + tail

def dimension(shape):
    heights = [sum(w >= c for w in shape) for c in range(1, shape[0]+1)]
    hooks = prod(w-c+heights[c-1]-i for i, w in enumerate(shape)
                 for c in range(1, w+1))
    return exact_div(factorial(sum(shape)), hooks)

@cache
def correction(n, j):
    assert n < 3*(j+2)
    excess = n - 2*j - 2
    e = sum(dimension((j+1+b, j+1) + mu)**2
            for b in range(excess+1)
            for mu in partitions(excess-b, j+1))
    if excess == 0:
        assert e == exact_div(comb(2*j+2, j+1), j+2)**2
    return e

def minor(x):
    return x[1]**2 - x[0]*x[2]

def sign(x):
    return (x > 0) - (x < 0)

results = []
for d in range(-2, 9):
    row = []
    for k in range(26, 65):
        n = 2*k + 2 + d
        js = (k-1, k, k+1)
        S = tuple(surrogate(n, j) for j in js)
        E = tuple(correction(n, j) for j in js)
        P = tuple(s-e for s, e in zip(S, E))
        assert min(P) > 0
        u, m = minor(S), minor(P)
        margin = Fraction(m, P[0]*P[2])
        row.append((n, k, d, u, m, margin))
        if (k, d) == (26, 0):
            direct = tuple(sum(dimension((j,) + mu)**2
                               for mu in partitions(n-j, j)) for j in js)
            assert direct == P
            print("Direct RSK check (n,k,d):", (n,k,d))
            print("Corrections:", E, "corrected masses:", P, "corrected minor:", m)
        if m <= 0:
            print("NONPOSITIVE (n,k,d):", (n,k,d), "P:", P, "minor:", m,
                  "surrogate minor:", u)
    results.extend(row)
    changes = [sign(m-u) for _,_,_,u,m,_ in row]
    print("d =", d, "positive surrogate / corrected:",
          sum(r[3]>0 for r in row), sum(r[4]>0 for r in row),
          "raw minor decreased / unchanged / increased:",
          *(changes.count(v) for v in (-1,0,1)),
          "floor(10^6 * minimum corrected relative margin):",
          (10**6 * min(r[5] for r in row)) // 1)

worst = min(results, key=lambda r: r[5])
print("Total:", len(results), "minimum corrected relative margin at (n,k,d):",
      worst[:3], "floor(10^12 * margin):", (10**12 * worst[5]) // 1)
nonzero = [(Fraction(abs(m-u),abs(u)), (n,k,d))
           for n,k,d,u,m,_ in results if u]
change, where = max(nonzero)
if change:
    power = len(str(change.numerator)) - len(str(change.denominator))
    if change < Fraction(10)**power:
        power -= 1
    print("Maximum |corrected-surrogate minor|/|surrogate minor| at:", where,
          "in [10^e,10^(e+1)) with e =", power)
```
