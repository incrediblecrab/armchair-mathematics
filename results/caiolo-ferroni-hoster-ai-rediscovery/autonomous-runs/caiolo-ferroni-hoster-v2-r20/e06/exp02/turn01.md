```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod

ranks = [tuple(i + 1 for i in range(4) if mask >> i & 1)
         for mask in range(16)]

@cache
def compositions(n, length):
    if length == 1:
        return ((n,),)
    return tuple((i,) + tail for i in range(n + 1)
                 for tail in compositions(n - i, length - 1))

def history(increments):
    d, out = 0, []
    for inc in increments:
        d += inc
        if inc:
            out.append(d)
    return tuple(out)

# Choose k active weak summands, label them in increasing summand order,
# then distribute each total rank increment among them and the dense one.
def patterns(S):
    counts = Counter()
    gaps = tuple(b - a for a, b in zip((0,) + S, S))
    for k in range(1 + sum(gaps)):
        for rows in product(*(compositions(d, k + 1) for d in gaps)):
            hs = [history(row[i] for row in rows) for i in range(k + 1)]
            if all(hs[1:]):
                counts[k, hs[0], tuple(sorted(hs[1:]))] += 1
    return counts

tables = [patterns(S) for S in ranks]

def subspace_flags(s):
    gb = [[1]]
    for n in range(1, 6):
        gb.append([1] + [gb[n-1][k-1] + s**k * gb[n-1][k]
                         for k in range(1, n)] + [1])
    return {S: prod(gb[b][a] for a, b in zip(S, S[1:] + (5,)))
            for S in ranks}

def compute(q):
    m = q**9
    choices = [comb(m, k) for k in range(5)]
    weak, dense = subspace_flags(q), subspace_flags(q*q)
    f = [sum(n * choices[k] * dense[h] * prod(weak[t] for t in hs)
             for (k, h, hs), n in table.items()) for table in tables]
    beta = f.copy()
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    A, B, C = beta[15], beta[14] + beta[13] + beta[11], beta[10]

    # Independently expand the incidence product (F*) (zeta^rev)^sgn
    # by Props. 4.6-4.7, using the actual gap to the truncation top.
    if q in (2, 3):
        for x in range(5):
            brackets = [sum(x**j for j in range(d)) for d in range(7)]
            H = sum((-1)**len(S) * n * brackets[5 - max((0,) + S)]
                    * prod(brackets[1 + b - a] for a, b in zip((0,) + S, S))
                    for S, n in zip(ranks, f))
            assert H == A*(1+x)**4 + B*x*(1+x)**2 + C*x*x
    return A, B, C

# Degree bound: a dimension-e final subspace history has field-size
# degree <= 4e. With dense dimension d, total h<=4 and k active weak
# summands, the q-degree is <= 8d + 4(h-d) + 9k <= 13h <= 52.
# Hence 105 integer evaluations determine even the discriminant exactly.
qs = range(2, 107)
abc = [compute(q) for q in qs]
cols = dict(zip(("A", "B", "C"), zip(*abc)))
cols["B-A-C"] = [b-a-c for a,b,c in abc]
cols["D"] = [b*b-4*a*c for a,b,c in abc]
cols["5B^2-121AC"] = [5*b*b-121*a*c for a,b,c in abc]

def newton(values):
    row, coeff = list(values), []
    while row:
        coeff.append(row[0])
        row = [b-a for a,b in zip(row, row[1:])]
    while coeff and not coeff[-1]:
        coeff.pop()
    return coeff

for name, vals in cols.items():
    u = newton(vals)  # coefficients of binom(q-2,j)
    deg = len(u)-1
    assert deg <= (104 if name in ("D", "5B^2-121AC") else 52)
    print(name, "degree", deg, "leading", Fraction(u[-1], factorial(deg)),
          "Newton signs (+,0,-)", (sum(v>0 for v in u), u.count(0), sum(v<0 for v in u)),
          "minimum", min(u))

for q in (2, 3, 5, 16, 101):
    a,b,c = abc[q-2]
    print("q =", q, "floor(10^12 R) =", 10**12*b*b//(4*a*c))
    if q == 2:
        print("q=2 gamma =", (a,b,c), "discriminant =", b*b-4*a*c)
```
