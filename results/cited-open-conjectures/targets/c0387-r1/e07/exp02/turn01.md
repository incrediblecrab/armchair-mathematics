```python
from itertools import combinations_with_replacement, permutations, product
from math import comb

def gamma(h):
    s = len(h) - 1
    assert h == h[::-1], h
    g = []
    for i in range(s // 2 + 1):
        g.append(h[i] - sum(g[j] * comb(s - 2*j, i-j) for j in range(i)))
    return g

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c

A = [[1], [1]]
for n in range(2, 7):
    prev = A[-1] + [0]
    A.append([(j+1)*prev[j] + ((n-j)*prev[j-1] if j else 0)
              for j in range(n)])
B = []
for p in range(7):
    h = [1] + [0]*p
    for b in range(1, p+1):
        for j, c in enumerate(A[b]):
            h[j+1] += comb(p, b)*c
    B.append(gamma(h))

def assignment_gamma(p, rows):
    choices = [[-1] + [v for v, mask in enumerate(rows) if mask >> j & 1]
               for j in range(p)]
    out = [0] * ((p+len(rows))//2 + 1)
    for f in product(*choices):
        term = B[f.count(-1)]
        for v in set(f) - {-1}:
            term = mul(term, [0] + gamma(A[f.count(v)]))
        for i, c in enumerate(term):
            out[i] += c
    return out

def dilation_counts(p, rows):
    # All k-fold sums of the displayed generators, with no digit carries.
    # These are all lattice points of kP: negative units take one slot
    # apiece, positive centers take separate slots, and each positive leaf
    # independently uses free slots or slots of compatible centers.
    m, d = len(rows), p + len(rows)
    w = [(2*d+1)**j for j in range(d)]
    origin = sum(w)
    leaf = [sum(w[m+j] for j in range(p) if mask >> j & 1)
            for mask in range(1 << p)]
    shifts = {origin - wi for wi in w} | {origin + a for a in leaf}
    for v, mask in enumerate(rows):
        shifts.update(origin + w[v] + a for sub, a in enumerate(leaf)
                      if sub & ~mask == 0)
    bits, counts = 1, [1]
    for k in range(1, d+1):
        nxt = 0
        for shift in shifts:
            nxt |= bits << shift
        bits = nxt
        counts.append(bits.bit_count())
    return counts

def reps(m, p):
    maps = [[sum(1 << perm[j] for j in range(p) if mask >> j & 1)
             for mask in range(1 << p)] for perm in permutations(range(p))]
    for rows in combinations_with_replacement(range(1 << p), m):
        if all(rows <= tuple(sorted(mp[x] for x in rows)) for mp in maps):
            yield rows

def examine(p, rows):
    d = p + len(rows)
    L = dilation_counts(p, rows)
    h = [sum((-1)**j * comb(d+1, j) * L[i-j] for j in range(i+1))
         for i in range(d+1)]
    g = gamma(h)
    assert h[-1] == 1 and g == assignment_gamma(p, rows), (p, rows, L, h, g)
    return L, h, g

total = labelled = entries = negatives = 0
for d in range(2, 7):
    counts = []
    for m in range(1, d):
        p = d-m
        n = 0
        for rows in reps(m, p):
            _, _, g = examine(p, rows)
            n += 1
            entries += len(g)
            negatives += sum(x < 0 for x in g)
        total += n
        labelled += 2**(p*m)
        counts.append(n)
    print("dimension", d, "orbit counts by increasing M:", counts)
print("orbits, labelled incidence matrices, gamma entries across orbits, negatives:",
      total, labelled, entries, negatives)
for p, rows in [(3, (3, 5, 6)), (3, (1, 1, 1)), (4, (11, 13))]:
    print("p, center compatibility masks:", p, rows, "L, h*, gamma:", examine(p, rows))
```
