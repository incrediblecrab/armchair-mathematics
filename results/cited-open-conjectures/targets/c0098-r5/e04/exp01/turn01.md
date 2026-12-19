```python
from itertools import combinations
from math import gcd
from sympy import primerange, primitive_root

def normalize(v, p):
    inv = pow(next(x for x in v if x), -1, p)
    return tuple(x * inv % p for x in v)

def exponent_classes(n):
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    seen, reps, eligible = set(), [], 0
    for E in combinations(range(n), 3):  # includes exponent zero
        if gcd(n, *E) != 1:
            continue
        eligible += 1
        if E not in seen:
            reps.append(E)
            seen.update(tuple(sorted(u * e % n for e in E)) for u in units)
    assert len(seen) == eligible
    return reps, eligible

def search(p):
    n = p - 1
    g = int(primitive_root(p))
    powers = [[pow(g, k * e % n, p) for k in range(n)] for e in range(n)]
    reps, eligible = exponent_classes(n)

    def orbit_directions(E, cap):
        xs, ys, zs = (powers[e] for e in E)
        steps = [tuple(pow(g, (e - pivot) % n, p) for e in E) for pivot in E]
        found = set()

        def add_orbit(v):
            pivot = next(i for i, x in enumerate(v) if x)
            hx, hy, hz = steps[pivot]
            w = normalize(v, p)
            while w not in found:
                found.add(w)
                x, y, z = w
                w = (x * hx % p, y * hy % p, z * hz % p)

        add_orbit((1, 1, 1))
        assert len(found) == n // gcd(n, E[1] - E[0], E[2] - E[0])
        # Ratios g^k and g^(-k) exchange endpoints up to diagonal action.
        for k in range(1, n // 2 + 1):
            add_orbit(((xs[k] - 1) % p, (ys[k] - 1) % p, (zs[k] - 1) % p))
            if len(found) > cap:
                return None
        return found

    def verify_pairs(E, expected):
        points = [(0, 0, 0)] + [
            tuple(pow(t, e, p) for e in E) for t in range(1, p)
        ]
        assert len(set(points)) == p
        dirs = {
            normalize(tuple((y - x) % p for x, y in zip(A, B)), p)
            for A, B in combinations(points, 2)
        }
        assert dirs == expected
        frame = [points[t] for t in (1, g, g * g % p)]
        (a, b, c), (d, e, f), (h, i, j) = frame
        det = (a*(e*j-f*i) - b*(d*j-f*h) + c*(d*i-e*h)) % p
        assert det != 0
        return frame, det, sorted(dirs)

    hits = []
    for E in reps:
        dirs = orbit_directions(E, p)
        if dirs is not None:
            frame, det, full = verify_pairs(E, dirs)
            print("COUNTEREXAMPLE", dict(p=p, exponents=E, generator=g,
                  frame_from_origin=frame, determinant=det, D=len(full),
                  normalized_directions=full), flush=True)
            hits.append((len(dirs), E))

    # Determine the actual minimum, not the size at which a search was pruned.
    if hits:
        best, witness = min(hits)
        ties = sum(d == best for d, _ in hits)
    else:
        best, witness, ties = p*p + p + 1, None, 0
        for E in reps:
            dirs = orbit_directions(E, best)
            if dirs is None:
                continue
            if len(dirs) < best:
                best, witness, ties = len(dirs), E, 0
            ties += 1
        verify_pairs(witness, orbit_directions(witness, best))

    print(p, eligible, len(reps), len(hits), best, best-p, witness, ties, flush=True)
    return eligible, len(reps), len(hits)

print("p | eligible unordered triples | classes | D<=p classes | min D | min D-p | minimizing exponents | minimizing classes")
rows = [search(int(p)) for p in primerange(19, 128)]
print("TOTAL primes, unordered triples, classes, survivors:",
      len(rows), *(sum(column) for column in zip(*rows)))
```
