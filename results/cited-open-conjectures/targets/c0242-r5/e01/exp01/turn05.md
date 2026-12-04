```python
from itertools import combinations

n, h, M = 8194, 4097, 273
mass, second = [0]*M, [0]*M
w = 1
for k in range(n+1):
    a = (k-h) % M
    mass[a] += w
    second[a] += w*(k-h)**2
    w = -w*(n-k)//(k+1)
assert sum(mass) == sum(second) == 0

def separation(pairs, joint):
    # Once H and -H are disjoint, even overlapping pairs cannot cancel.
    for e in range(1, 65):
        q = 1 << e
        if joint:
            H = {(x % q, y % q) for x, y in pairs}
            opposite = {(-x % q, -y % q) for x, y in H}
        else:
            H = {x % q for x, y in pairs}
            opposite = {-x % q for x in H}
        if H.isdisjoint(opposite):
            return e, len(H)
    return None

for m in (91, 13, 21, 39, 273):
    radii = range(3, m//2+1)
    def reflected(row, a):
        return sum(row[a::m]) + sum(row[m-a::m])
    v = {a: (reflected(mass, a), reflected(second, a)) for a in radii}
    pairs = [(v[a][0]+v[b][0], v[a][1]+v[b][1])
             for a, b in combinations(radii, 2)]
    print("m =", m, "pair sums =", len(pairs),
          "first separating (exponent e for modulus 2^e, |H|):",
          "zeroth moment", separation(pairs, False),
          "zeroth and centered second", separation(pairs, True))
```
