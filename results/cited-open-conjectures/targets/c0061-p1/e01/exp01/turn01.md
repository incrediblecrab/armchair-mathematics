```python
from functools import cache
from itertools import combinations
from math import comb

def shapes(n):
    delta = tuple(range(n - 1, -1, -1))
    lam = tuple(2 * x for x in delta)
    mu = (n + 1,) + (n - 1,) * (n - 2) + (n - 3,)
    return delta, lam, mu

# Multiply by the Vandermonde. The Schur coefficient is the coefficient
# of x^(mu+delta) in Alt(x^lambda * product_{i<j}(x_i+t*x_j)).
# Start with every factor contributing t*x_j. Switching edge i<j to x_i
# raises exponent i, lowers exponent j, and removes one power of t.
def signed_counts(n, d):
    delta, lam, mu = shapes(n)
    base = tuple(lam[i] + i for i in range(n))
    target = tuple(mu[i] + delta[i] for i in range(n))

    @cache
    def visit(unused, incoming, left):
        if not incoming:
            return (int(left == 0), 0)
        i = n - len(incoming)
        even = odd = 0
        for j, exponent in enumerate(target):
            bit = 1 << j
            if not unused & bit:
                continue
            outgoing = exponent - base[i] + incoming[0]
            if not 0 <= outgoing <= min(left, n - i - 1):
                continue
            flip = (unused & (bit - 1)).bit_count() % 2
            for ends in combinations(range(n - i - 1), outgoing):
                pending = list(incoming[1:])
                for k in ends:
                    pending[k] += 1
                e, o = visit(unused ^ bit, tuple(pending), left - outgoing)
                if flip:
                    e, o = o, e
                even += e
                odd += o
        return even, odd

    return visit((1 << n) - 1, (0,) * n, d)

# Independent family calculation: extract x^beta in the signed alternant
# of x^delta product(1+u*x_i/x_j), after removing the common rectangle.
# Assign beta[j] to the last variable; its incident edges contribute
# u^a e_a(x_1,...,x_{m-1}) with a=-beta[j]. Tied exponents vanish.
@cache
def alternant(beta):
    m = len(beta)
    if not m:
        return (1,)
    result = [0] * (comb(m, 2) + 1)
    for j, exponent in enumerate(beta):
        a = -exponent
        if not 0 <= a < m:
            continue
        sign = (-1) ** (m - 1 - j)
        rest = [x - 1 for x in beta[:j] + beta[j+1:]]
        for chosen in combinations(range(m - 1), a):
            child = rest.copy()
            for k in chosen:
                child[k] -= 1
            if any(x == y for x, y in zip(child, child[1:])):
                continue
            for k, c in enumerate(alternant(tuple(child))):
                result[k + a] += sign * c
    return tuple(result)

for r in range(1, 13):
    n, d = 2*r + 6, 3*r + 5
    delta, lam, mu = shapes(n)
    D = comb(n, 2)
    beta = tuple(m + x - (n - 1) for m, x in zip(mu, delta))
    F = alternant(beta)
    predicted = r + 3 - 2*comb(r + 1, 3) + comb(r + 1, 5)
    print(f"r={r} n={n} t_degree={D-d} coefficient={F[d]} predicted={predicted}")
    assert F[d] == predicted
    if r == 3:
        even, odd = signed_counts(n, d)
        print("lambda =", lam, "mu =", mu)
        print("direct even and odd counts =", even, odd, "difference =", even - odd)
        print("full Schur coefficient (t-degree, coefficient) =",
              [(D-k, c) for k, c in reversed(list(enumerate(F))) if c])
        assert even - odd == F[d]
```
