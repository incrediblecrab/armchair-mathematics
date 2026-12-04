```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter

# Projective directions in F_3^3; this also covers rank two by embedding a plane.
def normalize(v):
    a = next(x for x in v if x % 3)
    return tuple((x * pow(a, -1, 3)) % 3 for x in v)

def cross(a, b):
    return tuple((a[(i+1)%3]*b[(i+2)%3] - a[(i+2)%3]*b[(i+1)%3]) % 3
                 for i in range(3))

points = sorted({normalize(v) for v in product(range(3), repeat=3) if any(v)})
frames = list(combinations(range(len(points)), 2))
normal = [normalize(cross(points[a], points[b])) for a, b in frames]
independent = {(a, b, c) for a, b, c in product(range(len(points)), repeat=3)
               if sum(x*y for x, y in zip(cross(points[a], points[b]), points[c])) % 3}

# For three fibers, can one adjustable direction from each generate their joint span?
counts = Counter()
for i, j, k in combinations_with_replacement(range(len(frames)), 3):
    joint = 2 if normal[i] == normal[j] == normal[k] else 3
    best = 1
    for a, b, c in product(frames[i], frames[j], frames[k]):
        if (a, b, c) in independent:
            best = 3
            break
        if a != b or a != c:
            best = 2
    counts[joint, best] += 1
print("frame triples: (joint rank, best transversal rank) -> count", sorted(counts.items()))
assert all(joint == best for joint, best in counts)

# A fixed quotient template: take 2q terms at even-parity vertices and q elsewhere.
V = list(product(range(2), repeat=3))
h = [2 if sum(v) % 2 == 0 else 1 for v in V]
print("length and quotient sums, in units of q:",
      sum(h), tuple(sum(t*v[d] for t,v in zip(h,V)) for d in range(3)))

# Direct feasibility check on a palette whose directions span only a plane
# modulo 3, but generate a subgroup with three generators when q > 3.
for q in (3, 9, 27):
    B = [(i, i*i, i+1) for i in range(8)]
    U = [(1, i, 3*(i//2)) for i in range(8)]
    W = [(0, 1, 3*(i%3)) for i in range(8)]
    for a, b, c in product(range(q), repeat=3):
        y = [a, 0, 0, 0, 0, 0, 0, 0]
        z = [q-1 if t == 2 else 0 for t in h]
        z[1], z[2] = b, c
        t = [q*s for s in h]
        x = [t[i]-y[i]-z[i] for i in range(8)]
        height = tuple(sum(t[i]*B[i][d]+y[i]*U[i][d]+z[i]*W[i][d]
                           for i in range(8)) % q for d in range(3))
        if any(height):
            continue
        quotient = tuple(sum(ti*v[d] for ti,v in zip(t,V)) % (3*q) for d in range(3))
        assert not any(quotient) and sum(t) == 12*q
        assert all(0 <= x[i] <= q+1+(i in (0,7)) and
                   0 <= y[i] < q and 0 <= z[i] < q for i in range(8))
        print("q =", q, "witness (x,y,z) in vertex order 000..111:",
              list(zip(x,y,z)), "sum =", quotient + height)
        break
    else:
        raise AssertionError(("no witness", q))
```
