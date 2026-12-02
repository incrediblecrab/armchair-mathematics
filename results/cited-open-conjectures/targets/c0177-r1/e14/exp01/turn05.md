```python
from functools import cache
from fractions import Fraction
from itertools import groupby
from math import comb, factorial, gcd, prod

# Independent census audit: Burnside on vertex permutations, without using
# cubic augmentation, edge orbits from the generator, or its canonical labels.
def partitions(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n + 1):
        for p in partitions(n - k, k):
            yield (k,) + p

@cache
def fixed(state):
    if not state:
        return 1
    length, degree = state[-1]
    rest = list(state[:-1])

    # Edge orbits between cycles of lengths l,m contribute m/g and l/g
    # to the two per-vertex degrees, where g=gcd(l,m).
    def outside(start, need):
        if not need:
            return fixed(tuple(sorted(x for x in rest if x[1])))
        count = 0
        for j in range(start, len(rest)):
            m, d = rest[j]
            g = gcd(length, m)
            a, b = m // g, length // g
            for q in range(1, 1 + min(g, need // a, d // b)):
                rest[j] = (m, d - q*b)
                count += comb(g, q) * outside(j + 1, need - q*a)
            rest[j] = (m, d)
        return count

    # Within one permutation cycle each offset orbit uses degree two,
    # except the antipodal matching (available only for even lengths).
    total = 0
    pairs = (length - 1) // 2
    for antipodal in range(1 + int(length % 2 == 0)):
        for q in range(1 + min(pairs, (degree - antipodal) // 2)):
            total += comb(pairs, q) * outside(0, degree - antipodal - 2*q)
    return total

def burnside(n, defect):
    # The sole degree-two vertex is fixed, so permute the other n-1 vertices.
    total = Fraction()
    for p in partitions(n - defect):
        z = 1
        for length, block in groupby(p):
            k = len(tuple(block))
            z *= length**k * factorial(k)
        state = [(k, 3) for k in p] + [(1, 2)] * defect
        total += Fraction(fixed(tuple(sorted(state))), z)
    assert total.denominator == 1
    return int(total)

limit = 20
allc = [burnside(n, 0) if n % 2 == 0 else 0 for n in range(limit+1)]
allo = [burnside(n, 1) if n % 2 else 0 for n in range(limit+1)]
c, o = [0]*(limit+1), [0]*(limit+1)
multisets = [1] + [0]*limit
for n in range(1, limit+1):
    c[n] = allc[n] - multisets[n]
    assert c[n] >= 0
    if c[n]:
        old = multisets[:]
        for j in range(1, limit//n + 1):
            ways = comb(c[n]+j-1, j)
            for i in range(limit - j*n + 1):
                multisets[i+j*n] += ways * old[i]
    o[n] = allo[n] - sum(o[k]*allc[n-k] for k in range(1,n))
assert multisets == allc
print("Independent connected cubic:", c[4::2])
print("Independent connected one-defect:", o[5::2])
two = [o[n-1]+o[n-3] for n in range(4,21,2)]
print("Adjacent two-defect from unique inverse:", two)
reported_c = [1,2,5,19,85,509,4060,41301,510489]
reported_o = [1,4,19,114,839,7618,83134,1059165]
reported_t = [0,1,5,23,133,953,8457,90752,1142299]
print("Agreement by family:", c[4::2] == reported_c, o[5::2] == reported_o, two == reported_t)
print("Totals (excluding triangle):", sum(c), sum(o), sum(two))
```
