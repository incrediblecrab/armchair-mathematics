```python
from collections import Counter
from itertools import combinations, product

B = 10

def orbit(p):
    return tuple(sorted(map(abs, p), reverse=True))

def prefix(p):
    a, b, c = p
    return (a, a + b, a + b + c)

def dim(p):
    a, b, c = p
    return 5*a + 3*b + c

def neg(p):
    return tuple(-v for v in p)

axes = [tuple(int(i == j) for j in range(3)) for i in range(3)]
diagonals = [tuple(e[i] + s*f[i] for i in range(3))
             for e, f in combinations(axes, 2) for s in (1, -1)]
roots = axes + diagonals
coroots = [tuple(2*v for v in e) for e in axes] + diagonals

def length(p):
    values = [sum(a*b for a, b in zip(root, p)) for root in roots]
    return sum(abs(v) - int(v > 0) for v in values)

orb = {p: orbit(p) for p in product(range(-B, B+1), repeat=3)
       if sum(p) % 2 == 0}
L = {p: length(p) for p in orb}
multiplicity = Counter(orb.values())
dominants = sorted(multiplicity)
P = {p: prefix(p) for p in dominants}

def le(p, q):
    return all(a <= b for a, b in zip(P[p], P[q]))

ideal = {q: {p for p in dominants if le(p, q)} for q in dominants}

# All projected reflection endpoints in the cube, before restricting the top.
star = {}
for mu in dominants:
    x = neg(mu)
    assert L[x] == dim(mu)
    endpoints = []
    for r in coroots:
        for sign in (-1, 1):
            step = tuple(sign*v for v in r)
            y = tuple(a+b for a, b in zip(x, step))
            while y in orb:
                endpoints.append(y)
                y = tuple(a+b for a, b in zip(y, step))
    assert len(set(endpoints)) == len(endpoints)
    assert all(L[y] != L[x] for y in endpoints)
    star[mu] = endpoints

totals = Counter()
by_a = {}
defects = Counter()
least_rise = Counter()
best_disjoint = None
failures = []

for lam in dominants:
    I = ideal[lam]
    D = dim(lam)
    chords = {mu: [y for y in star[mu] if orb[y] in I] for mu in I}
    q = {mu: len(ys) - D for mu, ys in chords.items()}
    assert min(q.values()) >= 0 and q[lam] == 0
    pos = {p for p in I if q[p] > 0}
    row = Counter(tops=1, orbit_bases=len(I), signed_cosets=sum(multiplicity[p] for p in I),
                  zero_bases=len(I)-len(pos), positive_bases=len(pos))
    defects.update(q.values())

    for mu in sorted(I - pos):
        x = neg(mu)
        up = [y for y in chords[mu] if L[y] > L[x]]
        assert len(up) == D - L[x], (lam, mu, up)
        above = sorted(nu for nu in pos if mu in ideal[nu])
        if not above:
            continue
        row["zero_below_positive"] += 1
        disjoint = [nu for nu in above if set(mu).isdisjoint(nu)]
        row["zero_below_disjoint_positive"] += bool(disjoint)
        detectors = sorted((L[y]-L[x], y, len(chords[orb[y]]), q[orb[y]])
                           for y in up if q[orb[y]] > 0)
        if not detectors:
            row["failures"] += 1
            nu = (disjoint or above)[0]
            failures.append((lam, mu, nu, D, len(chords[nu]),
                             sorted((y, L[y], len(chords[orb[y]])) for y in up)))
        else:
            least_rise[detectors[0][0]] += 1
            if disjoint:
                nu = disjoint[0]
                example = (D, lam, mu, nu, len(chords[nu]), L[x], detectors)
                if best_disjoint is None or example[:4] < best_disjoint[:4]:
                    best_disjoint = example

    totals.update(row)
    by_a.setdefault(lam[0], Counter()).update(row)

cols = ("tops", "orbit_bases", "signed_cosets", "zero_bases", "positive_bases",
        "zero_below_positive", "zero_below_disjoint_positive", "failures")
print("columns:", *cols)
for a, row in sorted(by_a.items()):
    print("a =", a, ":", *(row[k] for k in cols))
print("total:", *(totals[k] for k in cols))
print("orbit defect histogram:", sorted(defects.items()))
print("least positive upward chord rise per qualifying base:", sorted(least_rise.items()))
if best_disjoint is not None:
    print("disjoint example (dimension, lambda, mu, nu, degree(nu), L(-mu), "
          "detectors[rise, signed endpoint, degree, defect]):", best_disjoint)
for f in failures:
    print("FAIL (lambda, mu, nu, dimension, degree(nu), "
          "all upward endpoints[point, length, degree]):", f)
```
