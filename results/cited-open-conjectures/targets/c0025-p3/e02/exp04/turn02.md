```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, prod
from random import Random
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Construct the actual degree-819 permutations over F_8 = F_2[z]/(z^3+z+1).
mul = np.zeros((8, 8), dtype=np.uint8)
for i in range(8):
    for j in range(8):
        a, b, v = i, j, 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a <<= 1
            if a & 8:
                a ^= 11
        mul[i, j] = v
inv = [0] + [int(np.flatnonzero(mul[i] == 1)[0]) for i in range(1, 8)]

def mm(a, b):
    return np.bitwise_xor.reduce(mul[a[:, :, None], b[None, :, :]], axis=1)

E = np.eye(8, dtype=np.uint8)
def root(i, t, negative=False):
    a = E.copy()
    positions = [((0,1),(5,4)), ((1,2),(6,5)),
                 ((2,3),(7,6)), ((2,7),(3,6))][i]
    for r, c in positions:
        a[r, c] = t
    return a.T if negative else a

gens = [root(1, 1)]
for neg in (False, True):
    for t in (1, 2, 4):
        u = mul[t, t]
        gens.append(mm(mm(root(0, t, neg), root(2, u, neg)),
                       root(3, mul[u, u], neg)))
gens.append(root(1, 1, True))

def plane_basis(x):
    j = np.flatnonzero(x.any(axis=0))[0]
    if not x[0, j]:
        x = x[::-1].copy()
    x[0] = mul[inv[x[0, j]], x[0]]
    x[1] ^= mul[x[1, j], x[0]]
    k = np.flatnonzero(x[1])[0]
    x[1] = mul[inv[x[1, k]], x[1]]
    x[0] ^= mul[x[0, k], x[1]]
    return x

planes = [E[:2].copy()]
index = {planes[0].tobytes(): 0}
parents, images = [], [[] for _ in gens]
for i, X in enumerate(planes):
    for j, g in enumerate(gens):
        Y = plane_basis(mm(X, g.T))
        k = Y.tobytes()
        if k not in index:
            index[k] = len(planes)
            planes.append(Y)
            parents.append((i, j))
        images[j].append(index[k])

n = len(planes)
assert n == 819
P = np.array(images, dtype=np.uint16)
idp = np.arange(n, dtype=np.uint16)
sym = [Permutation(a) for a in images]
G, H = PermutationGroup(sym), PermutationGroup(sym[:-1])
order = int(G.order())
assert order == 211341312 and H.order() * n == order and np.all(P[:-1, 0] == 0)
base = list(map(int, G.base))
levels = [np.array([p.array_form for p in tr.values()], dtype=np.uint16)
          for tr in H.basic_transversals]
assert prod(map(len, levels)) == order // n
print("degree, group order, stabilizer order, base:", n, order, order//n, base, flush=True)

T = np.empty((n,n), dtype=np.uint16)
T[0] = idp
for i, (parent, j) in enumerate(parents, 1):
    T[i] = P[j, T[parent]]
assert np.array_equal(T[:,0], idp)
rows = np.arange(n)[:,None]
Ti = np.empty_like(T)
Ti[rows, T] = idp

def power(x, k):
    y = idp
    while k:
        if k & 1:
            y = x[y]
        x = x[x]
        k >>= 1
    return y

# Random words only locate representatives; their orders, fixed-point counts,
# conjugacy, class sizes, and exhaustiveness are all checked exactly.
rng = Random(819)
seed, x = {}, idp
for trial in range(10000):
    for _ in range(15):
        x = P[rng.randrange(len(P)), x]
    if np.any(x == idp):
        continue
    for o in (6, 7, 13, 21):
        if o not in seed and np.array_equal(power(x, o), idp) and all(
            not np.array_equal(power(x, k), idp) for k in range(1, o) if o % k == 0
        ):
            if o != 6 or not np.any(power(x, 2) == idp):
                seed[o] = x
    if len(seed) == 4:
        break
assert len(seed) == 4
seed[3] = power(seed[6], 2)

# A base-image tuple identifies a group element uniquely. For each target y=x^e
# tabulate t_i^-1 y t_i. Matching these against h x h^-1 for every h in H
# counts all conjugators t_i h, including all centralizing elements when e=1.
targets, conjugators = {}, {}
for o, x in seed.items():
    table = defaultdict(Counter)
    for e in range(1, o):
        if gcd(e, o) == 1:
            y = power(x, e)
            assert not np.any(y == idp)
            for s in Ti[rows, y[T[:,base]]]:
                table[s.tobytes()][e] += 1
    targets[o], conjugators[o] = table, Counter()

def blocks(i):
    if i == len(levels):
        yield idp[None,:]
        return
    trans = levels[i]
    for rest in blocks(i+1):
        step = max(1, 512//len(rest))
        for j in range(0, len(trans), step):
            yield trans[j:j+step, rest].reshape(-1, n)

freq = np.zeros(n+1, dtype=np.int64)
for h in blocks(0):
    freq += np.bincount(np.count_nonzero(h == idp, axis=1), minlength=n+1)
    r = np.arange(len(h))[:,None]
    hi = np.empty_like(h)
    hi[r, h] = idp
    b = hi[:,base]
    for o, x in seed.items():
        signatures = h[r, x[b]]
        for s, m in Counter(map(bytes, signatures)).items():
            hit = targets[o].get(s)
            if hit:
                for e, v in hit.items():
                    conjugators[o][e] += m*v

assert freq[0] == 0 and freq.sum() == order//n
hist = {k:int(hk) for k, hk in enumerate(freq) if hk}
assert all((n*hk) % k == 0 for k, hk in hist.items())
D = order - sum(n*hk//k for k,hk in hist.items())
print("stabilizer histogram {fixed points: number of elements}:", hist)
print("zero columns: order, conjugate generator powers, number of classes, centralizer, class size")
class_sum = 0
for o in sorted(seed):
    c = conjugators[o][1]
    units = [e for e in range(1,o) if gcd(e,o) == 1]
    assert c > 0 and all(conjugators[o][e] in (0,c) for e in units)
    same = [e for e in units if conjugators[o][e]]
    assert len(units) % len(same) == 0 and order % c == 0
    count, size = len(units)//len(same), order//c
    print(o, same, count, c, size)
    class_sum += count*size
assert class_sum == D
print("sum of zero-column class sizes =", class_sum, "out of", order,
      "delta =", Fraction(D, order), "margin =", 325*D-89*order)
```
