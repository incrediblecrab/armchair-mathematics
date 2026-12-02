```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt

S = [(1, p, q) for p, q in product((-1, 1), repeat=2)]

def norm(a):
    return sum(x*x for x in a)

def counted(a):
    return any(x % 5 == 0 for x in a)

def reflect(a, s):
    d = sum(x*y for x, y in zip(a, s))
    if d % 3:
        return None
    return tuple(x - 2*(d//3)*y for x, y in zip(a, s))

# Modulo 15 suffices: integrality depends on a mod 3, and changing
# a by 15v changes an integral reflected image by 15v - 10(s.v)s.
hist = Counter()
for a in product(range(15), repeat=3):
    if norm(a) % 15 != 2:
        continue
    good = counted(a)
    assert sum(x % 5 == 0 for x in a) == int(good)
    if not good:
        assert all(x*x % 5 == 4 for x in a)
    images = []
    for s in S:
        b = reflect(a, s)
        if b is not None:
            assert norm(b) == norm(a) and reflect(b, s) == a
            images.append(b)
    assert len(images) == 2
    crossings = sum(counted(b) != good for b in images)
    if not good:
        assert crossings >= 1
    hist[("counted" if good else "missed", crossings)] += 1
print("Residue classes by (source, number of crossing reflections):", sorted(hist.items()))

# Compute actual G/T for n=3k, counting every ordered signed triple.
K = 1024
limit = 60*K + 2
T, G = [0]*(K+1), [0]*(K+1)
orbits = [[] for _ in range(K+1)]
for a in range(isqrt(limit//3) + 1):
    for b in range(a, isqrt((limit-a*a)//2) + 1):
        for c in range(b, isqrt(limit-a*a-b*b) + 1):
            t = a*a + b*b + c*c
            k, rem = divmod(t-2, 60)
            if rem or not 1 <= k <= K:
                continue
            perms = 1 if a == c else 3 if a == b or b == c else 6
            weight = perms * 2**sum(x != 0 for x in (a,b,c))
            good = counted((a,b,c))
            T[k] += weight
            G[k] += weight*good
            orbits[k].append(((a,b,c), weight, good))

assert all(T[k] > 0 and 3*G[k] >= T[k] for k in range(1, K+1))
minimum = min(Fraction(G[k], T[k]) for k in range(1, K+1))
ties = [k for k in range(1, K+1) if Fraction(G[k], T[k]) == minimum]
k = ties[0]
print("k range:", (1,K), "minimum G/T:", minimum, "number attaining it:", len(ties))
print("First minimum: n, t, G, T, r_f =", 3*k, 60*k+2, G[k], T[k], G[k]//3)
print("Its orbits (sorted absolute triple, multiplicity, counted):", orbits[k])
```
