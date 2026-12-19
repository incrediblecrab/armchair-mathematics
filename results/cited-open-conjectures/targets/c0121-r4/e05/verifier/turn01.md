```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from operator import add, sub

N = 10
T = ((0,5),(1,4),(1,5),(2,4),(0,8),(6,8),(5,8))
U = ((2,9),(3,7),(0,2),(7,9),(2,7),(3,5),(3,6))
M = (((2,9),1), ((3,7),1), ((0,2),28), ((7,9),4))
boundary = {(i,i+1) for i in range(N-1)} | {(0,N-1)}
zero = (0,) * (N-3)

def crosses(x, y):
    i,j = x
    k,l = y
    return i < k < j < l or k < i < l < j

def multiply(P, Q):
    out = Counter()
    for u, cu in P.items():
        for v, cv in Q.items():
            out[tuple(map(add, u, v))] += cu * cv
    return out

def expand(seed):
    assert len(seed) == len(set(seed)) == N-3
    assert all(0 <= i < j < N and (i,j) not in boundary for i,j in seed)
    assert not any(crosses(x,y) for x,y in combinations(seed, 2))
    basis = {s: tuple(int(i == k) for i in range(N-3))
             for k,s in enumerate(seed)}

    @cache
    def p(i, j):
        if (i,j) in boundary:
            return Counter({zero: 1})
        if (i,j) in basis:
            return Counter({basis[i,j]: 1})
        other = next(s for s in seed if crosses((i,j), s))
        a,b,c,d = sorted((i,j) + other)
        num = multiply(p(a,b), p(c,d)) + multiply(p(a,d), p(b,c))
        return Counter({tuple(map(sub, u, basis[other])): v
                        for u,v in num.items()})

    factors = []
    for edge, power in M:
        P = Counter({zero: 1})
        for _ in range(power):
            P = multiply(P, p(*edge))
        factors.append(P)
    result = Counter({zero: 1})
    for P in sorted(factors, key=len):
        result = multiply(result, P)
    return result

print("U expansion:", dict(expand(U)))
P = expand(T)
fixed = (-19,-10,18,0,-5,-4)
S = {u[0]: v for u,v in P.items() if u[1:] == fixed}
print("T slice (q, coefficient):", sorted(S.items()))
for q, middle in sorted(S.items()):
    left, right = S.get(q-1, 0), S.get(q+1, 0)
    if left and right:
        print("q:", q, "strict valley:", middle < min(left, right),
              "LC difference:", middle**2 - left*right,
              "LC ratio:", Fraction(middle**2, left*right))
```
