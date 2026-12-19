```python
import itertools
import math
import random
from collections import Counter, defaultdict
from fractions import Fraction

import numpy as np

# Construct F4(2) on the 26-dimensional short-root ideal of its
# Chevalley Lie algebra. Root coordinates are doubled to avoid fractions.
I4 = range(4)
short = sorted(
    {tuple(2*s if j == i else 0 for j in I4) for i in I4 for s in (-1, 1)}
    | set(itertools.product((-1, 1), repeat=4))
)
long = {tuple(2*s if k == i else 2*t if k == j else 0 for k in I4)
        for i, j in itertools.combinations(I4, 2)
        for s, t in itertools.product((-1, 1), repeat=2)}
roots = set(short) | long
pos = {b: i for i, b in enumerate(short)}
alpha = [(0, 2, -2, 0), (0, 0, 2, -2), (0, 0, 0, 2), (1, -1, -1, -1)]
dot = lambda a, b: sum(x*y for x, y in zip(a, b))
add = lambda a, n, b: tuple(x+n*y for x, y in zip(a, b))
eye = tuple(1 << j for j in range(26))

def apply(A, v):
    y = 0
    while v:
        bit = v & -v
        y ^= A[bit.bit_length()-1]
        v ^= bit
    return y

def mul(A, B):
    return tuple(apply(A, b) for b in B)

X, N = [], []
for i, a in enumerate(alpha):
    x, n = list(eye), list(eye)
    for j, b in enumerate(short):
        n[j] = 1 << pos[add(b, -2*dot(a, b)//dot(a, a), a)]
        if b == tuple(-z for z in a):
            x[j] ^= (1 << pos[a]) | (1 << (22+i))
        else:
            p = 0
            while add(b, -p-1, a) in roots:
                p += 1
            k = 1
            while (c := add(b, k, a)) in roots:
                if math.comb(p+k, k) % 2:
                    x[j] ^= 1 << pos[c]
                k += 1
    for j in (2, 3):
        if (2*dot(a, alpha[j])//dot(alpha[j], alpha[j])) % 2:
            x[22+j] ^= 1 << pos[a]
            n[22+j] ^= 1 << (22+i)
    assert mul(x, x) == mul(n, n) == eye
    X.append(tuple(x))
    N.append(tuple(n))

# On the middle B2 subsystem the Ree map exchanges simple generators.
# Find its fixed upper unipotent group without choosing a Suzuki formula.
pairs = [(eye, eye)]
seen = set(pairs)
for a, b in pairs:
    for i, j in [(1, 2), (2, 1)]:
        pair = mul(X[i], a), mul(X[j], b)
        if pair not in seen:
            seen.add(pair)
            pairs.append(pair)
fixed = [a for a, b in pairs if a == b]
assert len(pairs) == 16 and len(fixed) == 4
u = next(a for a in fixed if mul(a, a) != eye)
w = mul(N[1], N[2])
gens = [mul(X[0], X[3]), mul(N[0], N[3]), u, mul(w, w)]

# Highest short root: its orbit is the point set, not the line set.
v0 = 1 << pos[(2, 0, 0, 0)]
points, ix = [v0], {v0: 0}
for v in points:
    for a in gens:
        z = apply(a, v)
        if z not in ix:
            ix[z] = len(points)
            points.append(z)
n = len(points)
assert n == 1755
full = [np.array([ix[apply(a, v)] for v in points], dtype=np.uint16) for a in gens]
one = np.arange(n, dtype=np.uint16)

def inv(g):
    h = np.empty_like(g)
    h[g] = one
    return h

rng = random.Random(224)
def word():
    g = one
    for _ in range(30):
        g = rng.choice(full)[g]
    return g

# Use only commutators. Prove these generate the entire simple derived
# group by reaching its known order via orbit-stabilizer.
S = []
T = [None]*n
T[0] = one
orbit = [0]
while len(S) < 4 or len(orbit) < n:
    a, b = word(), word()
    S.append(inv(a)[inv(b)[a[b]]])
    for i in orbit:
        for s in S:
            j = int(s[i])
            if T[j] is None:
                T[j] = s[T[i]]
                orbit.append(j)
T = np.stack(T)
Ti = np.stack([inv(t) for t in T])
order = 17971200
hs = order//n
hg, H, keys = [], [one], {one.tobytes()}
for i in orbit:
    for s in S:
        h = Ti[s[i]][s[T[i]]]
        if h.tobytes() in keys:
            continue
        hg.append(h)
        H, keys = [one], {one.tobytes()}
        for z in H:
            for a in hg:
                y = a[z]
                k = y.tobytes()
                if k not in keys:
                    keys.add(k)
                    H.append(y)
        if len(H) == hs:
            break
    if len(H) == hs:
        break
assert len(H)*n == order
del keys
H = np.stack(H)
assert np.all(H[:, 0] == 0)

# Independent exhaustive check on the total D: each nonderangement with
# f fixed points occurs in exactly f point stabilizers.
hist = Counter(map(int, np.count_nonzero(H == one, axis=1)))
Dcheck = order - n*sum(Fraction(k, f) for f, k in hist.items())
assert Dcheck.denominator == 1

# Count transporters d*g = k*d exactly. Every d is uniquely T[i]*h.
# Its values on 0 and g(0) cheaply discard most of the candidates.
probes = np.array(rng.sample(range(1, n), 10))
def transport(g, k, existence_only=False):
    col = H[:, g[0]]
    buckets = {int(y): np.flatnonzero(col == y) for y in np.unique(col)}
    count = 0
    for i in range(n):
        ids = buckets.get(int(Ti[i, k[i]]))
        if ids is None:
            continue
        t = T[i]
        for j in probes:
            ids = ids[t[H[ids, g[j]]] == k[t[H[ids, j]]]]
            if not len(ids):
                break
        for r in ids:
            d = t[H[r]]
            if np.array_equal(d[g], k[d]):
                if existence_only:
                    return True
                count += 1
    return count

def perm_order(g):
    r, x = 1, g
    while not np.array_equal(x, one):
        x = g[x]
        r += 1
        assert r <= 64
    return r

classes = defaultdict(list)
D = 0
for _ in range(3000):
    if D == Dcheck:
        break
    g = T[rng.randrange(n)][H[rng.randrange(hs)]]
    if np.any(g == one):
        continue
    a = g
    for _ in range(perm_order(g)-1):
        if not np.any(a == one):
            r = perm_order(a)
            if not any(transport(a, b, True) for b, _ in classes[r]):
                c = transport(a, a)
                assert c and order % c == 0
                size = order//c
                classes[r].append((a, size))
                D += size
                assert D <= Dcheck
        if D == Dcheck:
            break
        a = g[a]
assert D == Dcheck
print("q=2, simple derived group:", "degree", n, "|G|", order, "|H|", hs)
for r, entries in sorted(classes.items()):
    # No class of these orders meets H, so this gives the full ATLAS
    # letter range at each order; equal-sized classes need no tie-break.
    assert hs % r != 0
    for j, (_, size) in enumerate(entries):
        print(f"{r}{chr(65+j)}: fix=0, size={size}, centralizer={order//size}")
print("D =", D, "delta =", Fraction(D, order), "325D-89|G| =", 325*D-89*order)
print("independent stabilizer check (fixed points: multiplicity):", sorted(hist.items()))
```
