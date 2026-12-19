```python
from functools import cache
from fractions import Fraction
from math import comb, factorial, prod
from time import monotonic
import sympy as sp

start = monotonic()

def linear_from_values(values):
    result = Fraction(0)
    for k in range(1, len(values)):
        values = [b-a for a, b in zip(values, values[1:])]
        result += Fraction((-1)**(k-1) * values[0], k)
    return result

# Verify each (k,j) contribution separately, before any cancellation between types.
checks = 0
for L in range(1, 8):
    for k in range(1, 8):
        for j in range(1, k+1):
            r = k-j
            values = []
            for t in range(k+L+1):
                forbidden = sum(comb(x, j-1)*comb(t-1-x, r)*comb(t-1-x+L-1, L)
                                for x in range(t))
                vandermonde = sum(comb(m, r)*comb(L+r-1, m-1)*comb(t, j+m)
                                  for m in range(max(1, r), L+r+1))
                assert forbidden == vandermonde
                values.append(forbidden)
            expected = Fraction((-1)**(k-1)*j*factorial(k-1),
                                factorial(r)*prod(range(L+r, L+k+1)))
            assert -linear_from_values(values) == expected
            checks += 1
print("Forbidden-count, Vandermonde and signed linear-term checks:", checks, flush=True)

def diagram(C, nu):
    return [(i, i+j) for i, b in enumerate(C)
            for j in range(nu[i] if i < len(nu) else 0, b)]

def ideals(cells):
    bits = {p: 1 << i for i, p in enumerate(cells)}
    masks = [0]
    for (i, j), bit in bits.items():
        required = bits.get((i-1, j), 0) | bits.get((i, j-1), 0)
        masks += [m | bit for m in masks if (m & required) == required]
    return masks, bits

def marked_counts(cells, corner):
    n = len(cells)
    masks, bits = ideals(cells)
    mark = bits[corner]
    full = (1 << n)-1
    # Pack chain lengths as digits: each h(k,j) is at most n**n.
    width = n*n.bit_length()+1
    digit = (1 << width)-1
    before, after = {}, {}
    for I in masks:
        if not I & mark:
            before[I] = (sum(v for A, v in before.items() if A & I == A) << width) if I else 1
    for J in reversed(masks):
        if J & mark:
            after[J] = (sum(v for B, v in after.items() if B & J == J) << width) if J != full else 1
    # I -> J is the unique strict step at which the corner enters.
    packed = [0]*n
    for J, suffix in after.items():
        prefix = sum(v for I, v in before.items() if I & J == I)
        r = 0
        while suffix:
            packed[r] += prefix*(suffix & digit)
            suffix >>= width
            r += 1
    h = {}
    for r, v in enumerate(packed):
        a = 0
        while v:
            if v & digit:
                h[a+r+1, a+1] = v & digit
            v >>= width
            a += 1
    return h

@cache
def weight(n, k, j):
    r = k-j
    p = [(-1)**(k-1)*j*(factorial(k-1)//factorial(r))]
    # x=L-1: retain precisely the factors of (L)_{n+1} not cancelled.
    for d in (*range(r), *range(k+1, n+1)):
        p = [a*(d+1)+b for a, b in zip(p+[0], [0]+p)]
    return p

def numerator(C, nu):
    cells = diagram(C, nu)
    n = len(cells)
    h = marked_counts(cells, (0, C[0]-1))
    p = [0]*n
    for (k, j), count in h.items():
        for i, w in enumerate(weight(n, k, j)):
            p[i] += count*w
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p

def evaluate(p, x):
    s = 0
    for a in reversed(p):
        s = s*x+a
    return s

def coefficient(p, n, L):
    return Fraction(evaluate(p, L-1), prod(range(L, L+n+1)))

def chain_certificate(lam, mu):
    cells = diagram(lam, mu)
    masks, bits = ideals(cells)
    idx = {m: i for i, m in enumerate(masks)}
    edges = [[(idx[m ^ bit], i) for i, m in enumerate(masks)
              if m & bit and (m ^ bit) in idx] for bit in bits.values()]
    v = [1]+[0]*(len(masks)-1)
    counts = []
    for k in range(1, len(cells)+1):
        z = v.copy()
        for layer in edges:
            for a, b in layer:
                z[b] += z[a]
        v = [b-a for a, b in zip(v, z)]
        counts.append(v[-1])
    return counts, sum(Fraction((-1)**i*c, i+1) for i, c in enumerate(counts))

def sign_test(p):
    if min(p) >= 0:
        return None, p[0] == 0, False
    x = sp.Symbol("x")
    roots = sp.Poly.from_list(p[::-1], gens=x).intervals(inf=0, eps=sp.Rational(1, 4))
    candidates = {0}
    for (a, b), multiplicity in roots:
        candidates.update(range(max(0, int(sp.floor(a))-1), int(sp.ceiling(b))+2))
    # A negative integer run starts at zero or at the first integer after a root.
    negative = next((x+1 for x in sorted(candidates) if evaluate(p, x) < 0), None)
    return negative, any(evaluate(p, x) == 0 for x in candidates), True

def check_core(C, nu, L, p):
    lam, mu = (C[0]+L,)+C, (C[0],)+nu
    ck, exact = chain_certificate(lam, mu)
    assert exact == coefficient(p, sum(C)-sum(nu), L)
    return lam, mu, ck, exact

def inspect(C, nu):
    n = sum(C)-sum(nu)
    p = numerator(C, nu)
    witness, zero, isolated = sign_test(p)
    if witness is not None:
        print("NEGATIVE: lambda, mu, strict-chain counts, alternating sum:",
              check_core(C, nu, witness, p), flush=True)
        raise SystemExit
    return n, p, zero, isolated

for C, nu in [((6,4,2), ()), ((7,4,3,1), ()), ((8,5,3,1), ()),
              ((8,6,5,3,1), (5,2))]:
    n, p, zero, isolated = inspect(C, nu)
    for L in (1, 2, 5):
        check_core(C, nu, L, p)
    print("seed", C, nu, "numerator in ascending powers of L-1:", p,
          "linear at L=96:", coefficient(p, n, 96),
          "integer zero:", zero, "needed roots:", isolated, flush=True)

# Remove empty trailing rows and translate columns until the bottom inner part
# is zero. This preserves the marked poset. To prepend a row of length u,
# strictness requires a+u>C[0]; overlap requires a<=C[0].
def cores(n):
    yield (n,), ()
    for u in range(1, n):
        for C, nu in cores(n-u):
            v = nu[0] if nu else 0
            for a in range(max(0, C[0]+1-u), C[0]+1):
                if a > v or a == v == 0:
                    yield (a+u,)+C, ((a,)+nu if a else ())

for n in range(1, 16):
    total = zeros = root_tests = 0
    minimum = None
    for C, nu in cores(n):
        if total % 32 == 0 and monotonic()-start > 235:
            print("partial size", n, "tested", total, "integer zeros", zeros,
                  "root tests", root_tests, "minimum at L=1", minimum, flush=True)
            raise SystemExit
        _, p, zero, isolated = inspect(C, nu)
        total += 1
        zeros += zero
        root_tests += isolated
        entry = (coefficient(p, n, 1), C, nu)
        if minimum is None or entry < minimum:
            minimum = entry
    print("complete size", n, "cores", total, "integer zeros", zeros,
          "root tests", root_tests, "minimum at L=1", minimum, flush=True)
```
