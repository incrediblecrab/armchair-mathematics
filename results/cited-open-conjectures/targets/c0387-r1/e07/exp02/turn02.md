```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import comb, prod

def gamma(h):
    s = len(h) - 1
    assert h == h[::-1], h
    g = []
    for i in range(s//2 + 1):
        g.append(h[i] - sum(comb(s-2*j, i-j)*g[j] for j in range(i)))
    return tuple(g)

A = [(1,), (1,)]
for n in range(2, 8):
    prev = A[-1] + (0,)
    A.append(tuple((j+1)*prev[j] + ((n-j)*prev[j-1] if j else 0)
                   for j in range(n)))
alpha = [gamma(h) for h in A]
B = []
for p in range(8):
    h = [1] + [0]*p
    for b in range(1, p+1):
        for j, v in enumerate(A[b]):
            h[j+1] += comb(p, b)*v
    B.append(gamma(h))

@cache
def assignment_term(u, sizes):
    f = B[u]
    for b in sizes:
        g = [0]*(len(f) + len(alpha[b]))
        for i, x in enumerate(f):
            for j, y in enumerate(alpha[b]):
                g[i+j+1] += x*y
        f = tuple(g)
    return f

def by_assignments(p, rows):
    choices = [[-1] + [v for v, mask in enumerate(rows) if mask >> j & 1]
               for j in range(p)]
    out = [0]*((p+len(rows))//2 + 1)
    for assignment in product(*choices):
        c = Counter(assignment)
        u = c.pop(-1, 0)
        for i, value in enumerate(assignment_term(u, tuple(sorted(c.values())))):
            out[i] += value
    return tuple(out)

@cache
def leaf_count(supply, n):
    # n is the dilation budget left after fixing signed center coordinates.
    ans = prod(n+1+c for c in supply)  # no negative leaf
    for t in range(1, n+1):
        # t is the total magnitude of negative leaves. Coefficient q
        # chooses their support; positive/nonnegative leaves use the rest.
        coeff = [1]
        for c in supply:
            v = n-t+1+c
            coeff = [v*a+b for a, b in zip(coeff+[0], [0]+coeff)]
        ans += sum(comb(t-1, q-1)*coeff[q]
                   for q in range(1, min(t, len(supply))+1))
    return ans

def by_lattice_points(p, rows):
    d = p+len(rows)
    profiles = Counter()
    attached = [tuple(j for j in range(p) if mask >> j & 1) for mask in rows]
    supply = [0]*p

    def visit(v, cost):
        if v == len(rows):
            profiles[cost, tuple(sorted(supply))] += 1
            return
        visit(v+1, cost)
        for a in range(1, d-cost+1):
            visit(v+1, cost+a)  # center coordinate -a
            for j in attached[v]:
                supply[j] += a
            visit(v+1, cost+a)  # center coordinate +a
            for j in attached[v]:
                supply[j] -= a

    visit(0, 0)
    L = [0]*(d+1)
    for (cost, caps), multiplicity in profiles.items():
        for k in range(cost, d+1):
            L[k] += multiplicity*leaf_count(caps, k-cost)
    h = [sum((-1)**j*comb(d+1, j)*L[k-j] for j in range(k+1))
         for k in range(d+1)]
    return L, h, gamma(h)

@cache
def mask_maps(p):
    return tuple(tuple(sum(1 << perm[j] for j in range(p) if mask >> j & 1)
                       for mask in range(1 << p))
                 for perm in permutations(range(p)))

def reps(m, p):
    seen = set()
    for rows in combinations_with_replacement(range(1 << p), m):
        if rows not in seen:
            seen.update(tuple(sorted(mp[x] for x in rows)) for mp in mask_maps(p))
            yield rows

orbits = labelled = entries = zero = negative = 0
for d in range(2, 8):
    counts = []
    for m in range(1, d):
        p = d-m
        n = 0
        for rows in reps(m, p):
            L, h, g = by_lattice_points(p, rows)
            prediction = by_assignments(p, rows)
            assert h[-1] == 1 and g == prediction, (p, rows, L, h, g, prediction)
            entries += len(g)
            zero += g.count(0)
            negative += sum(x < 0 for x in g)
            n += 1
        counts.append(n)
        orbits += n
        labelled += 2**(p*m)
    print("d =", d, "orbit counts by increasing M:", counts, flush=True)

print("orbits, labelled matrices, gamma entries, zeros, negatives:",
      orbits, labelled, entries, zero, negative)
for p, rows in [(3, (3, 5, 6)), (3, (1, 1, 1)), (4, (11, 13, 14))]:
    print("p, masks:", p, rows, "L(0..d), h*, gamma:", by_lattice_points(p, rows))
```
