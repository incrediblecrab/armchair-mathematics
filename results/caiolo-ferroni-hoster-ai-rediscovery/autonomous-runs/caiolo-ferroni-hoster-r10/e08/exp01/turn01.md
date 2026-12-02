```python
from itertools import combinations_with_replacement
from collections import Counter
from fractions import Fraction
from math import comb, factorial, gcd
import numpy as np

# Colors are exactly the possible neighborhoods in a bridgeless graph.
masks = [a for a in range(16) if a.bit_count() != 1]
words = np.array(list(combinations_with_replacement(range(len(masks)), 8)), dtype=np.int8)
C = np.stack([(words == j).sum(axis=1) for j in range(len(masks))], axis=1).astype(np.int16)
del words
unit = np.array([1 << (4*j) for j in range(len(masks))], dtype=np.int64)
C = C[np.argsort(C @ unit)]
keys = C @ unit
n = len(C)
assert n == comb(19, 8) and np.all(keys[:-1] < keys[1:])

# Fix the left side of a cut; every right vertex independently chooses its side.
# A cut of size one exists iff some minimum is one: if the minimum is zero,
# moving a right vertex to the other side costs either zero or at least two.
cut = np.array([[min((a & s).bit_count(), (a & (15 ^ s)).bit_count())
                 for s in range(16)] for a in masks], dtype=np.int16)
cut_sizes = C @ cut
valid = ~(cut_sizes == 1).any(axis=1)
# Zero cuts on the left are exactly the unions of left connected components.
c_left = np.array([int(v).bit_length()-1 for v in (cut_sizes == 0).sum(axis=1)])
assert np.all((1 << c_left) == (cut_sizes == 0).sum(axis=1))
edges = C @ np.array([a.bit_count() for a in masks])
rank = edges - 12 + c_left + C[:, 0]
R = int(rank[valid].max())
rows = [np.flatnonzero(valid & (rank == k)) for k in range(R+1)]
assert R == 21 and len(rows[0]) == len(rows[-1]) == 1
labels = factorial(8) // np.array([factorial(i) for i in range(9)])[C].prod(axis=1)
print("Bridgeless neighborhood histograms by nullity 0..21:", list(map(len, rows)))
print("Bridgeless labeled spanning graphs:", int(labels[valid].sum()), flush=True)

# Factor the local subset-zeta matrix into row additions A += B, processing
# larger A first so the row for B is still its original unit vector.
# On eight labeled right vertices, each such addition induces the binomial
# transform below on histograms. Their composition gives the full multinomial
# transition weights without enumerating each transition separately.
choose = np.array([[comb(i,j) if j <= i else 0 for j in range(9)] for i in range(9)])
shears = []
for a in sorted(range(len(masks)), key=lambda j: -masks[j].bit_count()):
    for b in range(len(masks)):
        if a == b or (masks[a] & masks[b]) != masks[b]:
            continue
        terms = []
        for j in range(1,9):
            src = np.flatnonzero(C[:,a] >= j).astype(np.int32)
            target_keys = keys[src] + j*(unit[b]-unit[a])
            dst = np.searchsorted(keys, target_keys).astype(np.int32)
            assert np.array_equal(keys[dst], target_keys)
            terms.append((src, dst, choose[C[src,a],j]))
        shears.append(terms)

def zeta(v):
    for terms in shears:
        old = v.copy()
        for src, dst, weight in terms:
            v[src] += weight * old[dst]
    return v

host = int(rows[21][0])
assert C[host, masks.index(15)] == 8
ones = valid.astype(object)
assert int(zeta(ones)[host]) == int(labels[valid].sum())

# Exact Kronecker evaluation. By Theorem 4.9 and the R-labeling, the sum of
# gamma coefficients is at most the number of maximal chains. Each chain is
# determined by its sequence of <=21 added edge labels, each chosen from 32.
# Thus every H* coefficient is <= 2^20 * 32^21 < B.
bits = 144
B = 1 << bits
D = [(-1)**u * ((B**(u+1)-1)//(B-1)) for u in range(R+1)]
h = np.zeros(n, dtype=object)
for k, ix in enumerate(rows):
    h[ix] = (-B)**k
for k in range(R):
    v = np.zeros(n, dtype=object)
    v[rows[k]] = h[rows[k]]
    z = zeta(v)
    assert np.array_equal(z[rows[k]], h[rows[k]])
    for r in range(k+1,R+1):
        h[rows[r]] -= D[r-k] * z[rows[r]]
assert int(h[rows[0][0]]) == 1

def coefficients(i):
    r = int(rank[i])
    value = int(h[i])
    assert value > 0
    p = tuple((value >> (bits*j)) & (B-1) for j in range(max(1,r)))
    assert value >> (bits*len(p)) == 0 and p == p[::-1] and p[0] > 0
    return p

def histogram_index(counts):
    key = sum(v*int(unit[masks.index(a)]) for a,v in counts.items())
    i = int(np.searchsorted(keys,key))
    assert keys[i] == key
    return i

# K_{2,4} with isolates: its cographic simplification is U_{3,4}.
assert coefficients(histogram_index({0:4, 3:4})) == (3,11,3)

def gamma(p):
    m = len(p)-1
    g = []
    for j in range(m//2+1):
        g.append(p[j] - sum(c*comb(m-2*i,j-i) for i,c in enumerate(g)))
    assert min(g) >= 0
    while len(g)>1 and g[-1] == 0:
        g.pop()
    return tuple(g)

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [v//d for v in p] if d != 1 else p

def remainder(a,b):
    # Positive scaling preserves the signs required by Sturm's theorem.
    a = list(a)
    lc = b[-1]
    while len(a) >= len(b):
        shift = len(a)-len(b)
        q = a[-1] if lc > 0 else -a[-1]
        a = [abs(lc)*v for v in a]
        for j,c in enumerate(b):
            a[j+shift] -= q*c
        a = primitive(a)
    return a

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    seq = [primitive(g)]
    if len(g)>1:
        seq.append(primitive([j*g[j] for j in range(1,len(g))]))
        while len(seq[-1]) > 1:
            rem = remainder(seq[-2],seq[-1])
            if not rem:
                # A nonconstant gcd: explicitly take the square-free part.
                import sympy as sp
                p = sp.Poly.from_list(list(reversed(g)), sp.Symbol("t"), domain=sp.ZZ)
                sf = tuple(map(int,reversed(p.sqf_part().all_coeffs())))
                assert len(sf) < len(g)
                return sturm(sf)
            seq.append([-v for v in rem])
    return (len(g)-1,
            variations(p[-1]*(-1)**(len(p)-1) for p in seq),
            variations(p[0] for p in seq),
            variations(p[-1] for p in seq))

cache = {}
summary = Counter()
failures = []
for r,ix in enumerate(rows):
    for i in ix:
        g = gamma(coefficients(i))
        if g not in cache:
            cache[g] = sturm(g)
        sf, vm, vz, vp = cache[g]
        summary[(len(g)-1,sf,vm,vz,vp)] += 1
        if vm-vz != sf:
            failures.append((int(edges[i]),r,int(i),g,cache[g]))

print("Distinct gamma polynomials:", len(cache))
print("(degree, square-free degree, V(-inf), V(0), V(+inf)): histogram count")
for key,count in sorted(summary.items()):
    print(key,count)
print("Deficits:",len(failures))
for e,r,i,g,cert in sorted(failures)[:5]:
    print("CANDIDATE edges, rank, mask:count, ascending gamma, Sturm:",
          e,r,{a:int(v) for a,v in zip(masks,C[i]) if v},g,cert)

g = gamma(coefficients(host))
print("K_{4,8} ascending gamma:",g)
print("K_{4,8} square-free degree and variations:",cache[g])
grid = [-Fraction(2)**j for j in range(20,-41,-1)] + [Fraction(0)]
def sign_at(t):
    y = 0
    for v in reversed(g):
        y = y*t+v
    return (y>0)-(y<0)
signs = list(map(sign_at,grid))
print("K_{4,8} exact dyadic sign-change intervals:",
      [(str(a),str(b)) for a,b,s,t in zip(grid,grid[1:],signs,signs[1:]) if s*t < 0])
```
