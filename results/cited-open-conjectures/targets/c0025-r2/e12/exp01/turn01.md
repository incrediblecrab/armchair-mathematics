```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, prod
import numpy as np
import sympy as sp

q = 4
I = np.eye(4, dtype=np.int64)
# Columns are twice the Bourbaki simple roots, in Euclidean coordinates.
A = sp.Matrix([[0, 0, 0, 1], [2, 0, 0, -1],
               [-2, 2, 0, -1], [0, -2, 2, -1]])
gram = A.T * A
S = []
for i in range(4):
    s = I.copy()
    s[i] -= [int(2 * gram[i,j] / gram[i,i]) for j in range(4)]
    S.append(s)

W = [I]
idx = {I.tobytes(): 0}
for w in W:
    for s in S:
        u = w @ s
        if u.tobytes() not in idx:
            idx[u.tobytes()] = len(W)
            W.append(u)
assert len(W) == 1152
W = np.array(W)
roots = np.unique(W.transpose(0,2,1).reshape(-1,4), axis=0)
assert len(roots) == 48
axes = np.array(A.inv() * 2, dtype=np.int64)
axis_set = set(map(tuple, np.vstack([axes.T, -axes.T])))
in_B = [all(tuple(v) in axis_set for v in (w @ axes).T) for w in W]
assert sum(in_B) == 384

unseen = set(range(len(W)))
types = []
while unseen:
    j = min(unseen)
    orb = [j]
    unseen.remove(j)
    for k in orb:
        for s in S:
            h = idx[(s @ W[k] @ s).tobytes()]
            if h in unseen:
                unseen.remove(h)
                orb.append(h)
    types.append((j, len(orb), any(in_B[k] for k in orb)))
assert len(types) == 25
assert sum(size for _, size, hit in types if not hit) == 384

def torus(w):
    # A point v/d evaluates each simple root in Q/Z. It is fixed
    # precisely when (q*w.T-I)v = 0 modulo d.
    m = sp.Matrix(q*w.T-I)
    d = abs(int(m.det()))
    gens = np.array(m.adjugate().T, dtype=np.int64) % d
    pts = np.zeros((1,4), dtype=np.int64)
    for g in gens:
        base = set(map(tuple, pts))
        shift = g.copy()
        layers = [pts]
        while tuple(shift) not in base:
            layers.append((pts + shift) % d)
            shift = (shift + g) % d
        pts = np.concatenate(layers)
    assert len(pts) == d and np.all((pts @ np.array(m.T, dtype=np.int64)) % d == 0)
    return d, pts

cache = {}
positive_roots_vanishing = {}
def orbit_key(d, v):
    h = gcd(d, *map(int, v))
    n = d // h
    v = v // h
    place = np.array([n**3,n**2,n,1], dtype=np.int64)
    k = (n, int(v @ place))
    if k not in cache:
        images = (v @ W) % n
        codes = np.unique(images @ place)
        key = (n, int(codes[0]))
        cache.update(((n,int(a)), key) for a in codes)
        zeros = int(np.count_nonzero((roots @ v) % n == 0))
        assert zeros % 2 == 0
        positive_roots_vanishing[key] = zeros // 2
    return cache[k]

mass = defaultdict(Fraction)
hit_keys = set()
rows = []
for j, size, hit in types:
    d, pts = torus(W[j])
    counts = Counter(orbit_key(d,v) for v in pts)
    if hit:
        hit_keys.update(counts)
    # Weyl-weighted torus sum: for each semisimple class this sums
    # to the mass of its entire Jordan fibre, not just its semisimple part.
    for k, c in counts.items():
        mass[k] += Fraction(size*c, len(W)*d)
    rows.append((j,size,hit,d,counts))

assert len(mass) == q**4 and sum(mass.values()) == 1
miss = set(mass) - hit_keys
order_G = q**24 * prod(q**i-1 for i in (2,6,8,12))
cert = Counter()
for k in miss:
    N = positive_roots_vanishing[k]
    centralizer = Fraction(q**(2*N), 1) / mass[k]
    assert centralizer.denominator == 1
    C = int(centralizer)
    assert order_G % C == 0 and C & -C == q**N
    cert[k[0],N,C] += 1

bound = sum((mass[k] for k in miss), Fraction())
print("q, total semisimple classes, hit, miss:", q,len(mass),len(hit_keys),len(miss))
print("Missed (order, positive roots vanishing, centralizer order): multiplicity")
print(sorted(cert.items()))
print("3-cycle tori (W-class size, torus order, points in missed classes):")
print(sorted((size,d,sum(c for k,c in counts.items() if k in miss))
             for _,size,hit,d,counts in rows if not hit))
print("Missed Jordan-fibre proportion:", bound)
print("Certified derangements:", order_G * bound, "of", order_G)
print("Excess over 89/325:", bound-Fraction(89,325))
```
