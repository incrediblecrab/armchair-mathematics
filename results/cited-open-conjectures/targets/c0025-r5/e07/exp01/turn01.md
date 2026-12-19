```python
import numpy as np
from itertools import product
from collections import Counter
from math import gcd
from fractions import Fraction

# The 26-dimensional short-root module of F4 over F2, in a Chevalley basis.
roots = [tuple(s if j == i else 0 for j in range(4))
         for i in range(4) for s in (2, -2)] + list(product((1, -1), repeat=4))
ix = {v: i for i, v in enumerate(roots)}
simple = [(0, 2, -2, 0), (0, 0, 2, -2), (0, 0, 0, 2), (1, -1, -1, -1)]
one = tuple(1 << i for i in range(26))

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def root_element(i, sign):
    a = tuple(sign*x for x in simple[i])
    m = list(one)
    for j, b in enumerate(roots):
        if b == tuple(-x for x in a):
            m[j] ^= (1 << ix[a]) ^ (1 << (24+i-2))
        elif 2*dot(a, b) == -dot(a, a):
            m[j] ^= 1 << ix[tuple(x+y for x, y in zip(a, b))]
    if i >= 2:
        for j in (2, 3):
            if (2*dot(a, simple[j]) // dot(simple[j], simple[j])) % 2:
                m[24+j-2] ^= 1 << ix[a]
    return tuple(m)

def act(m, v):
    out = 0
    while v:
        t = v & -v
        out ^= m[t.bit_length()-1]
        v ^= t
    return out

def mul(a, b):
    return tuple(act(a, v) for v in b)

x = [root_element(i, 1) for i in range(4)]
w = [mul(x[i], mul(root_element(i, -1), x[i])) for i in range(4)]

# Fold F4 by the exceptional graph involution. In the middle B2,
# compute the graph-fixed positive subgroup, cyclic of order four.
u = [x[1], x[2], mul(w[1], mul(x[2], w[1])), mul(w[2], mul(x[1], w[2]))]
pairs = [(one, one)]
twisted = {one: one}
for a, b in pairs:
    for j in range(4):
        c, d = mul(u[j], a), mul(u[j ^ 1], b)
        if c not in twisted:
            twisted[c] = d
            pairs.append((c, d))
        else:
            assert twisted[c] == d
assert len(pairs) == 16
t = next(a for a, b in pairs if a == b and mul(a, a) != one)
t2 = mul(t, t)
assert mul(t2, t2) == one
v = mul(w[1], w[2])
even = [mul(x[0], x[3]), mul(w[0], w[3]), mul(v, v)]
ti = mul(t, t2)
# Index-two Schreier generators for the Tits simple group.
mats = even + [mul(ti, mul(a, t)) for a in even] + [t2]

pt = 1 << ix[(2, 0, 0, 0)]
points, num = [pt], {pt: 0}
for p in points:
    for a in mats:
        q = act(a, p)
        if q not in num:
            num[q] = len(points)
            points.append(q)
            assert len(points) <= 2925
n = len(points)
N = 17971200
assert n in (1755, 2925)
gens = [np.array([num[act(a, p)] for p in points], dtype=np.uint16) for a in mats]
I = np.arange(n, dtype=np.uint16)

# Z[z] takes 0 to z. Enumerate the stabilizer P of 0 by Schreier's lemma.
Z = np.empty((n, n), dtype=np.uint16)
Z[0] = I
orbit, visited = [0], {0}
for z in orbit:
    for g in gens:
        j = int(g[z])
        if j not in visited:
            Z[j] = g[Z[z]]
            visited.add(j)
            orbit.append(j)
assert len(orbit) == n
IZ = np.empty_like(Z)
IZ[np.arange(n)[:, None], Z] = I
P, keys, pg = [I], {I.tobytes()}, []
rng = np.random.default_rng(20261202)
for ii in rng.permutation(n*len(gens)):
    z, j = divmod(int(ii), len(gens))
    g = gens[j]
    h = IZ[g[z]][g[Z[z]]]
    if h.tobytes() not in keys:
        pg.append(h)
        for p in P:
            for a in pg:
                b = a[p]
                key = b.tobytes()
                if key not in keys:
                    keys.add(key)
                    P.append(b)
                    assert len(P)*n <= N
    if len(P)*n == N:
        break
assert len(P)*n == N
assert all(IZ[g[z]][g[Z[z]]].tobytes() in keys for g in gens for z in range(n))
A = np.stack(P)
del keys, P
print("Verified group order:", n, "*", len(A), "=", N, flush=True)

# A base detects the order exactly: take the lcm of its point-cycle lengths.
B, rows = [0], np.arange(len(A))
while len(rows) > 1:
    p = int(np.flatnonzero(A[rows[1]] != I)[0])
    B.append(p)
    rows = rows[A[rows, p] == p]
B = np.array(B, dtype=np.uint16)
remaining = set(range(n))
hist, reps, subdegrees = Counter(), {}, []
ri = np.arange(len(A))[:, None]
while remaining:
    z = min(remaining)
    O = np.unique(A[:, z])
    remaining.difference_update(map(int, O))
    subdegrees.append(len(O))
    cur = np.broadcast_to(B, (len(A), len(B))).copy()
    lengths = np.zeros_like(cur)
    for j in range(1, 65):
        cur = Z[z][A[ri, cur]]
        lengths[(lengths == 0) & (cur == B)] = j
        if np.all(lengths):
            break
    assert np.all(lengths)
    orders = np.lcm.reduce(lengths.astype(np.int64), axis=1)
    # P-conjugation gives the same order distribution in every coset over O.
    for k, count in zip(*np.unique(orders, return_counts=True)):
        k = int(k)
        hist[k] += int(count)*len(O)
        if k not in reps:
            reps[k] = Z[z][A[np.flatnonzero(orders == k)[0]]]
assert sum(hist.values()) == N
missing = {k: v for k, v in sorted(hist.items()) if all(d % k for d in (5, 12, 13))}
screen = sum(missing.values())
print("Subdegrees:", subdegrees, "order histogram:", sorted(hist.items()))
print("Absent-order screen:", missing, "total:", screen, "fraction:", Fraction(screen, N),
      "margin in elements:", screen-4921344, flush=True)

# PSL2(25) has cyclic semisimple tori of orders 12 and 13,
# and its other nonidentity elements have order 5. All 5- and 13-elements
# fix cosets since the index 2304 is prime to both primes.
# Determine the union of T-classes of generators of each subgroup of <y>.
AT = np.ascontiguousarray(A.T)
def transporter_count(a, b):
    # Count g=Z[z]*h satisfying g*a=b*g. Equality on B suffices.
    col = AT[int(a[0])]
    buckets = {int(j): np.flatnonzero(col == j) for j in np.unique(col)}
    total = 0
    for z, j in enumerate(IZ[np.arange(n), b]):
        alive = buckets.get(int(j))
        if alive is None:
            continue
        for p in B[1:]:
            good = Z[z, AT[a[p], alive]] == b[Z[z, AT[p, alive]]]
            alive = alive[good]
            if not len(alive):
                break
        total += len(alive)
    return total

y = reps[12]
yp = [I]
for j in range(12):
    yp.append(y[yp[-1]])
assert np.array_equal(yp[-1], I)
fixed = {1: 1, 5: hist[5], 13: hist[13]}
for k in (12, 6, 4, 3, 2):
    a = yp[12//k]
    transports = [transporter_count(a, yp[(12//k)*r])
                  for r in range(1, k) if gcd(r, k) == 1]
    c = transports[0]
    assert c and all(v in (0, c) for v in transports)
    mass, rem = divmod(N*len(transports), sum(transports))
    assert not rem
    fixed[k] = mass
    print("order", k, "centralizer", c, "normalizer", sum(transports),
          "elements rationally conjugate to chosen power", mass, "of", hist[k], flush=True)

if fixed[12] == hist[12]:
    # Every generator of a split torus of H is conjugate to a power of y.
    old_der = lambda k: k % 5 == 0 or k % 13 == 0
    assert sum(v for k, v in hist.items() if old_der(k)) == 4921344
    R = {k: v for k, v in fixed.items() if old_der(k)}
    L = {k: v-fixed.get(k, 0) for k, v in sorted(hist.items())
         if not old_der(k) and v != fixed.get(k, 0)}
    D = N - sum(fixed.values())
    assert D == 4921344 - sum(R.values()) + sum(L.values())
    print("Switched to fixer:", R, "R =", sum(R.values()))
    print("Switched to derangement:", L, "L =", sum(L.values()))
    print("D =", D, "delta =", Fraction(D, N), "325D-89|T| =", 325*D-89*N)
else:
    print("Order 12 has multiple rational classes; only the absent-order screen is unconditional.")
```
