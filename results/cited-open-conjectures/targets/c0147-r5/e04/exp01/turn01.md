```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial

def parts(n, cap, length):
    if n == 0:
        yield ()
    elif length:
        for j in range(min(n, cap), (n + length - 1) // length - 1, -1):
            for rest in parts(n - j, j, length - 1):
                yield (j,) + rest

@cache
def dominates(a, b):
    if len(a) > len(b):
        return False
    return all(sum(a[:i]) >= sum(b[:i]) for i in range(1, len(b) + 1))

def conjugate(a):
    return tuple(sum(x >= j for x in a) for j in range(1, a[0] + 1))

@cache
def interlacings(a, size, length):
    p = a + (0,) * (length + 1 - len(a))
    return tuple(tuple(x for x in u if x)
                 for u in product(*(range(p[i+1], p[i]+1) for i in range(length)))
                 if sum(u) == size)

@cache
def psi_factors(a, u, k):
    # Horizontal-strip P branching: product of b_u(c)/b_a(c) on R minus C.
    p = u + (0,) * (len(a) - len(u))
    added_cols = {j for i, x in enumerate(a) for j in range(p[i]+1, x+1)}
    factors = Counter()
    for i, x in enumerate(a):
        if x == p[i]:
            continue
        for j in range(1, p[i]+1):
            if j in added_cols:
                continue
            au, aa = p[i]-j, x-j
            lu = sum(y >= j for y in p[i+1:])
            la = sum(y >= j for y in a[i+1:])
            factors[k*au + lu+1] += 1
            factors[k*(au+1) + lu] -= 1
            factors[k*(aa+1) + la] += 1
            factors[k*aa + la+1] -= 1
    return tuple((e, m) for e, m in factors.items() if m)

delta = (3, 2, 1, 0)
perms = [(p, (-1)**sum(p[i] < p[j] for i in range(4) for j in range(i+1, 4)))
         for p in permutations(delta)]

@cache
def alternant(b):
    b4 = b + (0,)*(4-len(b))
    terms = Counter()
    for p, sign in perms:
        g = tuple(x+y-z for x,y,z in zip(b4, delta, p))
        if min(g) >= 0:
            terms[tuple(sorted(filter(None, g), reverse=True))] += sign
    return tuple((g, c) for g, c in terms.items() if c)

def check(r, k):
    mu = (4,) + (3,)*r + (2,1)
    target = conjugate(mu)
    n = sum(mu)
    shapes = sorted(a for a in parts(n, n, 4) if dominates(a, target))
    assert shapes[0] == target
    cell = [x-j + k*(1 + sum(y >= j for y in mu[i+1:]))
            for i,x in enumerate(mu) for j in range(1, x+1)]
    D = sum(e-1 for e in cell)
    H = D//2

    # Exact signed Kronecker decoding, not a heuristic modular sign test.
    # For one monomial, (2.5) has at most 2^n n! signed terms. Schur
    # extraction uses at most n! monomials. Division by (1-q)^n costs
    # at most binom(H+n-1,n-1) per term through degree H.
    bound = (1 << n) * factorial(n)**2 * comb(H+n-1, n-1)
    bits = bound.bit_length() + 2
    base = 1 << bits
    mask = (1 << (bits*(H+1))) - 1

    def apply(z, factors):
        for e, m in factors:
            if e > H or not z:
                continue
            if m > 0:
                for _ in range(m):
                    z = (z - (z << (bits*e))) & mask
            else:
                for _ in range(-m):
                    h = e
                    while h <= H:
                        z = (z + (z << (bits*h))) & mask
                        h *= 2
        return z

    @cache
    def monomial(a, b):
        if not dominates(a, b):
            return 0
        if a == b:
            return 1
        prev = b[:-1]
        z = 0
        for u in interlacings(a, sum(prev), len(prev)):
            w = monomial(u, prev)
            if w:
                z += apply(w, psi_factors(a, u, k))
        return z & mask

    norm_factors = Counter(cell)
    norm_factors[1] -= n
    norm = apply(1, norm_factors.items())
    v = {}
    counts = Counter()
    zero_shapes, negatives, holes = [], [], []
    minimum_ratio, maximum_ratio = None, None
    peak = (-1, (), -1)
    sample = None
    for a in shapes:
        row = {b: monomial(a, b) for b in shapes if dominates(a, b)}
        def T(b):
            return sum(c*row.get(g, 0) for g,c in alternant(b)) & mask
        assert T(a) == 1
        z = norm if a == target else 0
        for b in row:
            if b != a and v[b]:
                z -= T(b)*v[b]
        v[a] = z = z & mask

        half = []
        for d in range(H+1):
            c = z & (base-1)
            if c >= base//2:
                c -= base
            assert abs(c) <= bound
            half.append(c)
            z = (z-c) >> bits
        f = half + (half[-2::-1] if D % 2 == 0 else half[::-1])
        assert len(f) == D+1
        lam = conjugate(a)
        for d,c in enumerate(f):
            counts[(c>0)-(c<0)] += 1
            if c < 0 and len(negatives) < 8:
                negatives.append((mu, lam, k, d, c))
        if not any(f):
            zero_shapes.append(lam)
            continue
        lo = next(i for i,c in enumerate(f) if c)
        if any(c == 0 for c in f[lo:D-lo+1]):
            holes.append(lam)
        big = max(f)
        if big > peak[0]:
            peak = (big, lam, f.index(big))
        if a == (r+4, r+2, r, 1):
            sample = (lam, lo, f[lo], H, f[H])
        m0 = sum(f)
        m2 = sum(c*(2*d-D)**2 for d,c in enumerate(f))
        m4 = sum(c*(2*d-D)**4 for d,c in enumerate(f))
        if m2:
            s, t = Fraction(m0*m4, m2*m2), Fraction(m4, D*D*m2)
            minimum_ratio = s if minimum_ratio is None else min(s, minimum_ratio)
            maximum_ratio = t if maximum_ratio is None else max(t, maximum_ratio)
    monomial.cache_clear()
    print("r,k,D,shapes:", r,k,D,len(shapes), "positive,zero,negative degrees:",
          counts[1],counts[0],counts[-1], "zero shapes:",zero_shapes,
          "shapes with internal zeros:",len(holes), "negative examples:",negatives,
          "peak (value,lambda,d):",peak, "sample (lambda,lo,[q^lo],H,[q^H]):",sample,
          "moment extrema:",minimum_ratio,maximum_ratio, flush=True)
    return minimum_ratio, maximum_ratio

results = [check(r,k) for r in (3,4,5) for k in (3,4)]
print("Global moment cross-check:", min(s for s,t in results), max(t for s,t in results))
```
