```python
from itertools import combinations
from sympy import primerange, primitive_root

def pair_directions(p, a, b):
    points = [(t, pow(t, a, p), pow(t, b, p)) for t in range(p)]
    directions = set()
    for (x, y, z), (X, Y, Z) in combinations(points, 2):
        inv = pow(X - x, -1, p)
        directions.add((1, (Y - y) * inv % p, (Z - z) * inv % p))
    return directions

tested = hits = 0
for p in map(int, primerange(7, 102)):
    g = int(primitive_root(p))
    exponents = range(2, p)
    ratios = [0, *range(2, p)]  # r=0 includes all secants through the origin
    inv = [pow(r - 1, -1, p) for r in ratios]
    Q = {k: [((pow(r, k, p) - 1) * v) % p for r, v in zip(ratios, inv)]
         for k in exponents}
    scale = {k: pow(g, k - 1, p) for k in exponents}

    def orbit_directions(a, b):
        A, B = scale[a], scale[b]
        seen = set()
        for x, y in zip(Q[a], Q[b]):
            if (x, y) in seen:
                continue
            s, t = x, y
            while True:
                seen.add((x, y))
                x, y = A * x % p, B * y % p
                if (x, y) == (s, t):
                    break
        return seen

    best, minimizers = p*p + 1, []
    for a, b in combinations(exponents, 2):
        slopes = orbit_directions(a, b)
        d = len(slopes)
        tested += 1
        if d < best:
            best, minimizers = d, []
        if d == best:
            minimizers.append((a, b))
        if d <= p or p <= 13:
            direct = pair_directions(p, a, b)
            assert direct == {(1, x, y) for x, y in slopes}
            if d <= p:
                hits += 1
                print("COUNTEREXAMPLE (p,a,b,d):", (p,a,b,d),
                      "normalized directions:", sorted(direct), flush=True)

    for a, b in minimizers:
        direct = pair_directions(p, a, b)
        assert direct == {(1, x, y) for x, y in orbit_directions(a, b)}
    print(f"p={p} min_d={best} gap={best-p} minimizers={minimizers}", flush=True)
    if p == 7:
        print("First minimizer's normalized directions:",
              sorted(pair_directions(p, *minimizers[0])))
print("Total exponent pairs:", tested, "counterexamples:", hits)
```
