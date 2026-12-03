```python
from collections import Counter
from fractions import Fraction
from math import factorial, prod

# Monic field moduli, coefficients in ascending degree.
fields = [
    (2, [1, 1, 0, 1]), (3, [1, 0, 1]), (2, [1, 1, 0, 0, 1]),
    (5, [2, 0, 1]), (3, [1, 2, 0, 1]), (2, [1, 0, 1, 0, 0, 1]),
]
bound = Fraction(89, 325)

def field_tables(p, modulus):
    f = len(modulus) - 1
    q = p**f
    digits = [tuple(x // p**i % p for i in range(f)) for x in range(q)]

    def encode(v):
        return sum((c % p) * p**i for i, c in enumerate(v))

    def multiply(x, y):
        v = [0] * (2*f - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                v[i+j] += a*b
        for k in range(len(v)-1, f-1, -1):
            for j in range(f):
                v[k-f+j] -= v[k] * modulus[j]
        return encode(v[:f])

    add = [[encode(a+b for a, b in zip(x, y)) for y in digits] for x in digits]
    mul = [[multiply(x, y) for y in digits] for x in digits]
    inv = [None] + [mul[x].index(1) for x in range(1, q)]
    return add, mul, inv

def linear_fractionals(q, add, mul, inv):
    # Infinity is labelled q. The affine maps have no finite pole.
    for u in range(q):
        for v in range(1, q):
            yield bytes([add[u][mul[v][x]] for x in range(q)] + [q])
    # Each nonaffine map is uniquely u + v/(x+w), with v nonzero.
    for w in range(q):
        for v in range(1, q):
            offsets = [mul[v][inv[t]] if t else q for t in add[w]]
            for u in range(q):
                yield bytes([add[u][t] if t != q else q for t in offsets] + [u])

def alternating_class(g):
    n = len(g)
    visited = bytearray(n)
    cycles = []
    for a in range(n):
        if visited[a]:
            continue
        cycle = []
        x = a
        while not visited[x]:
            visited[x] = 1
            cycle.append(x)
            x = g[x]
        assert x == a
        cycles.append(cycle)
    if (n - len(cycles)) % 2:
        return None
    cycles.sort(key=len)
    lengths = tuple(map(len, cycles))
    if any(k % 2 == 0 for k in lengths) or len(set(lengths)) != len(lengths):
        return lengths, "*"
    # Flattening gives the images of 0,...,n-1 under a conjugator
    # from consecutive canonical cycles to these cycles.
    mask = parity = 0
    for cycle in cycles:
        for x in cycle:
            parity ^= (mask >> (x+1)).bit_count() & 1
            mask |= 1 << x
    return lengths, "-+"[1-parity]

def experiment(p, modulus):
    f = len(modulus) - 1
    q = p**f
    n = q + 1
    add, mul, inv = field_tables(p, modulus)
    identity = bytes(range(n))
    F = []
    for x in range(q):
        y = 1
        for _ in range(p):
            y = mul[y][x]
        F.append(y)
    F.append(q)
    twists = [identity]
    for _ in range(1, f):
        twists.append(bytes(F[x] for x in twists[-1]))
    assert len(set(twists)) == f and bytes(F[x] for x in twists[-1]) == identity

    seen = set()
    hits = Counter()
    for linear in linear_fractionals(q, add, mul, inv):
        for twist in twists:
            g = bytes(linear[x] for x in twist)
            assert g not in seen
            seen.add(g)
            key = alternating_class(g)
            if key is not None:
                hits[key] += 1
    assert len(seen) == f*q*(q*q-1)
    H = hits.total()
    assert len(seen) in (H, 2*H)

    S = Fraction(0)
    certificate = []
    for (lengths, half), count in sorted(hits.items()):
        mult = Counter(lengths)
        z = prod(k**m * factorial(m) for k, m in mult.items())
        centralizer = z//2 if half == "*" else z
        # Independently check that each met class fixes an integral number of cosets.
        assert (count * centralizer) % H == 0
        S += Fraction(1, centralizer)
        name = ".".join(str(k) if m == 1 else f"{k}^{m}" for k, m in mult.items())
        certificate.append(f"{name}{half}:{count}")
    delta = 1-S
    assert (delta * (factorial(n)//2)).denominator == 1
    print(f"q={q} |H|={H} index={factorial(n)//(2*H)} classes={len(hits)} "
          f"S={S} delta={delta} gap={delta-bound}", flush=True)
    print("  type[half]:elements_in_H", " ".join(certificate), flush=True)
    return delta, q

results = [experiment(p, modulus) for p, modulus in fields]
delta, q = min(results)
print(f"minimum at q={q}: {delta}; gap={delta-bound}; "
      f"counterexample parameters={[q for d, q in results if d < bound]}")
```
