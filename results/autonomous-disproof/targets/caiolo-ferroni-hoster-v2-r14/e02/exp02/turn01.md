```python
from itertools import accumulate
from functools import cache
from math import comb, factorial, prod
import sympy as s
from sympy.utilities.iterables import partitions

q, t = s.symbols("q t")

@cache
def gaussian(a, b):
    if b < 0 or b > a:
        return 0
    if b == 0 or b == a:
        return 1
    return s.expand(gaussian(a-1, b-1) + q**b * gaussian(a-1, b))

n = 5 + 10*(q-1) + 10*(q-1)**2
T = W = all_lines = all_incidences = ordered_pairs = 0
for j in range(4):
    m = 5-j
    for sizes in partitions(m):
        d = sum(sizes.values())
        if d < 2:
            continue
        labeled = factorial(m) // prod(factorial(k)**v * factorial(v)
                                      for k, v in sizes.items())
        # Cancel |GL_2(q)| against the first two falling-factorial factors.
        count = (comb(5, j) * labeled * (q-1)**(m-2)
                 * prod(q+1-i for i in range(2, d)))
        k = q+1 if j >= 2 else d if j == 1 else sum(v for a, v in sizes.items() if a >= 2)
        all_lines += count
        all_incidences += count*k
        ordered_pairs += count*k*(k-1)
        if j >= 2 or k >= 2:
            T += count
            W += count*(k-1)
T, W = map(s.expand, (T, W))
assert s.expand(all_lines - gaussian(5, 2)) == 0
assert s.expand(all_incidences - n*gaussian(4, 1)) == 0
assert s.expand(ordered_pairs - n*(n-1)) == 0

def alpha(mask):
    low = mask & 3
    r, count = [(0, 1), (1, n), (2, T), (2, T+W)][low]
    # Every rank-3 and rank-4 ambient flat is spanned by its RREF rows.
    for i in (3, 4):
        if mask & (1 << (i-1)):
            count *= gaussian(5-r, i-r)
            r = i
    return s.expand(count)

beta = [alpha(mask) for mask in range(16)]
for bit in (1, 2, 4, 8):
    for mask in range(16):
        if mask & bit:
            beta[mask] -= beta[mask ^ bit]
A, B, C = map(s.expand, (beta[15], sum(beta[15 ^ b] for b in (1, 2, 4)), beta[10]))
D = s.expand(B**2 - 4*A*C)
for name, f in [('T', T), ('W', W), ('A', A), ('B', B), ('C', C)]:
    print(name, '=', f)
for name, f in [('A', A), ('C', C), ('B-A-C', B-A-C), ('discriminant', D)]:
    p = s.Poly(f.subs(q, t+2), t)
    print(name, 'coefficients in ascending powers of q-2:', p.all_coeffs()[::-1])
for v in (2, 3, 4):
    print('q =', v, '(n,T,W,A,B,C,D) =', tuple(f.subs(q, v) for f in (n,T,W,A,B,C,D)))
print('leading term of B²/(4AC):', s.cancel(B**2/(4*A*C)).as_leading_term(q, cdir=1)
      if False else s.limit(B**2/(4*A*C*q), q, s.oo), 'times q')

# Independent q=2 computation of -inverse(bar((chi^rev)^sgn)).
# Each integer bitset represents a binary subspace, including its zero vector.
points = [v for v in range(1, 32) if v.bit_count() <= 3]
layer, rank = {1}, {1: 0}
for r in range(1, 6):
    nxt = set()
    for U in layer:
        vectors = [v for v in range(32) if U >> v & 1]
        for p in points:
            if not (U >> p & 1):
                nxt.add(U | sum(1 << (v ^ p) for v in vectors))
    rank.update(dict.fromkeys(nxt, r))
    layer = nxt
top, = layer
ordered = sorted(rank, key=rank.get)
H = {top: [1]}
for S in reversed(ordered[:-1]):
    rs = rank[S]
    H[S] = [0]*(5-rs)
    mu = {S: 1}
    for U in ordered:
        if U == S or S & U != S:
            continue
        d = rank[U]-rs
        profile = [0]*d
        for V, value in mu.items():
            if V & U == V:
                profile[rank[V]-rs] += value
        mu[U] = -sum(profile)
        for i, partial in enumerate(accumulate(profile)):
            ki = (-1)**(d+1)*partial
            for a, h in enumerate(H[U]):
                H[S][i+a] += ki*h
a, b, c = [int(f.subs(q, 2)) for f in (A, B, C)]
assert H[1] == [a, 4*a+b, 6*a+2*b+c, 4*a+b, a]
print('q=2 direct lattice H* coefficients, ascending:', H[1])
```
