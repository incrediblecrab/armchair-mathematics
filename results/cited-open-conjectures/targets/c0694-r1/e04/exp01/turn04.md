```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import factorial, prod
import sympy as sp

# Certify the implication from the K16 flip equation to the exact cover
# without assuming a representation-theoretic decomposition.
# Red: five fixed edges. Blue: a perfect matching. Their union has
# alternating cycles and three paths ending at the six non-red vertices.
def partitions(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

types = [(c, p) for p in combinations_with_replacement(range(6), 3)
         if sum(p) <= 5 for c in partitions(5 - sum(p))]
idx = {v: i for i, v in enumerate(types)}
red = [(2*i, 2*i+1) for i in range(5)]

def representative(c, p):
    pairs = iter(red)
    blue = []
    for k in c:
        block = [next(pairs) for _ in range(k)]
        blue.extend((block[i][1], block[(i+1) % k][0]) for i in range(k))
    for j,k in enumerate(p):
        u = 10 + 2*j
        for _ in range(k):
            a,b = next(pairs)
            blue.append((u,a))
            u = b
        blue.append((u,11+2*j))
    assert sorted(x for e in blue for x in e) == list(range(16))
    return blue

def classify(blue):
    parent = list(range(16))
    def root(x):
        while x != parent[x]:
            x = parent[x]
        return x
    for a,b in red + blue:
        parent[root(a)] = root(b)
    comp = defaultdict(list)
    for x in range(16):
        comp[root(x)].append(x)
    cycles, paths = [], []
    for vertices in comp.values():
        free = sum(x >= 10 for x in vertices)
        assert free in (0,2)
        (paths if free else cycles).append((len(vertices)-free)//2)
    return tuple(sorted(cycles)), tuple(sorted(paths))

def orbit_size(c,p):
    stab = prod((2*k)**m * factorial(m) for k,m in Counter(c).items())
    stab *= 2**3 * prod(factorial(m) for m in Counter(p).values())
    order = 2**5 * factorial(5) * factorial(6)
    assert order % stab == 0
    return order // stab

n = len(types)
sizes = [orbit_size(*v) for v in types]
B = sp.zeros(n)
for i,v in enumerate(types):
    m = representative(*v)
    assert classify(m) == v
    for s,t in combinations(range(8),2):
        a,b = m[s]
        c,d = m[t]
        keep = [e for j,e in enumerate(m) if j not in (s,t)]
        for change in [[(a,c),(b,d)], [(a,d),(b,c)]]:
            B[i,idx[classify(keep+change)]] += 1
assert all(sum(B.row(i)) == 56 for i in range(n))
assert all(sizes[i]*B[i,j] == sizes[j]*B[j,i] for i,j in combinations(range(n),2))
pin = idx[((1,1,1,1,1),(0,0,0))]
assert sum(sizes) == 2027025 and sizes[pin] == 15

L = B + 4*sp.eye(n)
z = sp.Symbol("z")
poly = L.charpoly(z).as_poly()
det = (-1)**n * poly.eval(0)
assert det != 0
assert L * sp.ones(n,1) == 60 * sp.ones(n,1)
print("five-edge stabilizer orbits:", n, "total matchings:",sum(sizes),
      "matchings containing the pin:",sizes[pin])
print("characteristic polynomial of the orbit flip matrix plus 4I:",sp.factor(poly.as_expr()))
print("exact determinant:",det,"modulo 101:", int(det)%101)
print("unique orbit-averaged activity:",sp.Rational(4,60),
      "sum over completions:",sizes[pin]*sp.Rational(4,60))
```
