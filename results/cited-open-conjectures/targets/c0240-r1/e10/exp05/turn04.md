```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import gcd
from random import Random

# A nonzero coset period gives a pivot coordinate. Compressing all other
# coordinates makes its two fibers identical; compressing preserves the
# downward-closed XOR condition. Thus maximal omissions share the pivot.
# Translate it to zero: only the ten anchored hosts D-b, b in D, matter.
# Their incidence is determined by equalities between two-term sums.

base = (0, 1, 2, 3, 5, 6, 7, 8)
# Let r=9+u, s=10+u+v, n=11+u+v+w, with u,v,w nonnegative.
N = (11, 1, 1, 1)
Dsym = [(a, 0, 0, 0) for a in base] + [(9, 1, 0, 0), (10, 1, 1, 0)]
sums = {tuple(x+y for x, y in zip(a, b))
        for a, b in combinations_with_replacement(Dsym, 2)}
planes = {(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)}
for a, b in combinations(sorted(sums), 2):
    for winding in (-1, 0, 1):
        k, x, y, z = (i-j-winding*h for i, j, h in zip(a, b, N))
        c = -k
        if not (x or y or z):
            continue
        if (min(x, y, z) >= 0 and c < 0) or (max(x, y, z) <= 0 and c > 0):
            continue
        coeff = (x, y, z, c)
        g = gcd(*coeff)
        if next(t for t in coeff[:3] if t) < 0:
            g = -g
        planes.add(tuple(t//g for t in coeff))

# Preserve every equality at a source simultaneously. Its feasible flat
# intersected with the orthant has a vertex (minimize u+v+w, then take
# a vertex of the compact minimizing face). Extra equalities are harmless.
planes = sorted(planes)
def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

cp = [[cross(a, b) for b in planes] for a in planes]
models = set()
for i, a in enumerate(planes):
    for j in range(i+1, len(planes)):
        b = planes[j]
        ab = cp[i][j]
        if ab == (0, 0, 0):
            continue
        for l in range(j+1, len(planes)):
            c = planes[l]
            det = sum(x*y for x, y in zip(ab, c))
            if not det:
                continue
            U, V, W = (a[3]*x+b[3]*y+c[3]*z
                       for x, y, z in zip(cp[j][l], cp[l][i], ab))
            if det < 0:
                det, U, V, W = -det, -U, -V, -W
            if min(U, V, W) < 0:
                continue
            g = gcd(det, U, V, W)
            q, U, V, W = (x//g for x in (det, U, V, W))
            models.add((11*q+U+V+W, q, 9*q+U, 10*q+U+V))

def points(model):
    m, q, R, S = model
    D = [q*i for i in base] + [R, S]
    assert len(set(D)) == 10 and 0 <= min(D) <= max(D) < m
    return D

def signature(model):
    m = model[0]
    seen, sig = {}, 0
    for i, (x, y) in enumerate(combinations_with_replacement(points(model), 2)):
        t = (x+y) % m
        prev = seen.get(t, 0)
        sig |= prev << (55*i)
        seen[t] = prev | (1 << i)
    return sig

reps = {}
for model in sorted(models):
    reps.setdefault(signature(model), model)
maximal = []
for sig in sorted(reps, key=int.bit_count, reverse=True):
    if not any((sig & t) == sig for t in maximal):
        maximal.append(sig)
assert all(any((sig & t) == sig for t in maximal) for sig in reps)
print("planes", len(planes), "vertices", len(models), "signatures", len(reps),
      "maximal signatures", len(maximal), "largest vertex order", max(m[0] for m in models),
      "maximal signature orders", sorted(Counter(reps[t][0] for t in maximal).items()),
      flush=True)

# A model preserving the source pair sums has a well-defined difference
# map a-b -> a'-b', injective on every anchored host D-b. Binary columns
# independent on all ten target anchored hosts therefore pull back.
def rank(cols):
    piv = {}
    for x in cols:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

def anchored_certificate(model):
    m, q, R, S = model
    D = points(model)
    H = [tuple((a-b) % m for a in D) for b in D]
    coords = sorted(set().union(*H))
    inc = {x: [i for i, h in enumerate(H) if x in h] for x in coords}
    rng = Random(f"{m}:{q}:{R}:{S}")
    for attempt in range(1, 201):
        order = coords.copy()
        rng.shuffle(order)
        span, col = [{0} for _ in H], {}
        for x in order:
            forbidden = set().union(*(span[i] for i in inc[x]))
            if len(forbidden) == 1024:
                break
            v = rng.randrange(1, 1024)
            while v in forbidden:
                v = rng.randrange(1, 1024)
            col[x] = v
            for i in inc[x]:
                span[i].update([z ^ v for z in span[i]])
        else:
            assert all(rank(col[x] for x in h) == 10 for h in H)
            return attempt, col
    return None

attempts, misses, example = Counter(), [], None
for t in maximal:
    model = reps[t]
    answer = anchored_certificate(model)
    if answer is None:
        misses.append(model)
    else:
        attempt, col = answer
        attempts[attempt] += 1
        if example is None or model > example[0]:
            example = (model, sorted(col.items()))
print("anchored certificates", sum(attempts.values()), "attempt histogram",
      sorted(attempts.items()), "verified rank-10 host tests", 10*sum(attempts.values()),
      "unresolved", misses, "example ((m,q,R,S), residue-column pairs)", example,
      flush=True)
```
