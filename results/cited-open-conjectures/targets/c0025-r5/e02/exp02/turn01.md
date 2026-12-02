```python
from collections import Counter
from itertools import product
from fractions import Fraction
from math import prod

# Discriminants and spinor norms are bits: 0 = square, 1 = nonsquare.
N = 11

def partitions(n, least=1):
    if n == 0:
        yield ()
    for i in range(least, n + 1):
        for rest in partitions(n - i, i):
            yield (i,) + rest

P = [list(partitions(n)) for n in range(N + 1)]

def sp(k):
    h = k // 2
    return 3**(h*h) * prod(3**(2*i) - 1 for i in range(1, h + 1))

def orth(k, disc):
    h = k // 2
    if not k:
        return 1
    if k % 2:
        return 2 * sp(k - 1)
    eps = 1 if disc == h % 2 else -1
    return 2 * 3**(h*(h-1)) * (3**h - eps) * prod(
        3**(2*i) - 1 for i in range(1, h))

def fixed_lines(rank, disc, radical):
    counts = [1, 0, 0]
    for j in range(rank):
        c = 2 if disc and j == 0 else 1
        counts = [counts[a] + 2*counts[(a-c) % 3] for a in range(3)]
    return tuple(3**radical * counts[a] // 2 for a in (1, 2))

def column_squares(p):
    return sum(min(i, j) for i in p for j in p)

# Wall parameters for either primary component at eigenvalue +1 or -1.
# Use the actual middle-layer quadratic form to label each odd block size.
def primary(n):
    for p in P[n]:
        mult = Counter(p)
        if any(k % 2 for i, k in mult.items() if i % 2 == 0):
            continue
        odds = [i for i in mult if i % 2]
        cdim = (column_squares(p) - sum(mult[i] for i in odds)) // 2
        rdim = sum(k*(k-1)//2 if i % 2 else k*(k+1)//2
                   for i, k in mult.items())
        for bits in product(range(2), repeat=len(odds)):
            b = dict(zip(odds, bits))
            # Each pair of layers off the middle contributes hyperbolic planes.
            disc = (sum((i//2)*k for i, k in mult.items()) + sum(bits)) % 2
            cent = 3**(cdim-rdim) * prod(
                orth(k, b[i]) if i % 2 else sp(k) for i, k in mult.items())
            # Only size-one blocks survive in the nondegenerate eigenspace quotient.
            lines = fixed_lines(mult[1], b.get(1, 0), len(p) - mult[1])
            yield disc, cent, lines

U = [list(primary(n)) for n in range(N + 1)]

# Monic polynomials, constant coefficient first. Trial division suffices:
# every reducible polynomial tested has a factor of degree at most five.
def divides(h, f):
    r = list(f)
    while len(r) >= len(h):
        c, shift = r[-1], len(r) - len(h)
        for j, a in enumerate(h):
            r[shift+j] = (r[shift+j] - c*a) % 3
        while r and not r[-1]:
            r.pop()
    return not r

irreds = []
def irreducible(f):
    return not any(divides(h, f) for h in irreds
                   if 2*(len(h)-1) <= len(f)-1)

for d in range(1, 6):
    for w in product(range(3), repeat=d):
        f = w + (1,)
        if f[0] and irreducible(f):
            irreds.append(f)

def at_minus_one(f):
    return sum(a*(-1)**i for i, a in enumerate(f)) % 3

# (half-dimension, unitary rather than GL, spinor bit for multiplicity one).
# Off the -1-primary space the spinor norm is det((I+g)/2).
factors = []
for f in irreds:
    mate = tuple(a*f[0] % 3 for a in reversed(f))
    if f < mate:
        v = at_minus_one(f)*at_minus_one(mate) % 3
        assert v in (1, 2)
        factors.append((len(f)-1, False, v-1))
for d in range(1, 6):
    for w in product(range(3), repeat=d):
        f = (1,) + w + w[:-1][::-1] + (1,)
        if irreducible(f):
            v = at_minus_one(f)
            assert v in (1, 2)
            factors.append((d, True, v-1))

# Enumerate all remaining primary class parameters, retaining multiplicity.
other = [(0, 0, 0, 1)]  # dimension, discriminant, spinor norm, O-centralizer
for d, unitary, bit in factors:
    options = []
    t = 3**d
    for length in range(1, N//(2*d) + 1):
        for p in P[length]:
            ks = tuple(Counter(p).values())
            cent = t**(column_squares(p) - sum(k*k for k in ks))
            for k in ks:
                cent *= t**(k*(k-1)//2) * prod(
                    t**i - ((-1)**i if unitary else 1) for i in range(1, k+1))
            # A reciprocal pair gives split type; a unitary line gives minus type.
            options.append((2*d*length, ((d + unitary)*length) % 2,
                            bit*length % 2, cent))
    new = list(other)
    for n, b, s, c in other:
        for j, e, a, h in options:
            if n+j <= N:
                new.append((n+j, b ^ e, s ^ a, c*h))
    other = new

for m in (3, 4, 5):
    n, ambient_disc = 2*m+1, m % 2  # z^2 plus m hyperbolic planes
    O = orth(n, ambient_disc)
    G = O // 4
    so_mass = retained = classes = 0
    D, moment = [0, 0], [0, 0]
    for j, b, s, c in other:
        for minus in range(0, n-j+1, 2):  # even exactly when determinant is +1
            plus = n-j-minus
            for bm, cm, fm in U[minus]:
                for bp, cp, fp in U[plus]:
                    if b ^ bm ^ bp != ambient_disc:
                        continue
                    # In odd dimension O and SO conjugacy classes coincide.
                    size, rem = divmod(O, c*cm*cp)
                    assert rem == 0
                    so_mass += size
                    # Unipotents have odd order; spin(-I on V_minus) = disc(V_minus).
                    if s ^ bm:
                        continue
                    classes += 1
                    retained += size
                    for a in range(2):
                        fixed = fp[a] + fm[a]
                        moment[a] += fixed*size
                        if fixed == 0:
                            D[a] += size
    assert so_mass == O//2 and retained == G
    assert moment == [G, G]  # independent transitivity check on each orbit
    degrees = fixed_lines(n, ambient_disc, 0)
    assert degrees == tuple(3**m*(3**m+i)//2 for i in (1, -1))
    print("m =", m, "|Omega| =", G, "retained SO classes =", classes,
          "retained class-size sum =", retained)
    for a, count in enumerate(D, 1):
        delta = Fraction(count, G)
        print(" norm =", a, "degree =", degrees[a-1], "D =", count,
              "delta =", delta, "approx =", round(float(delta), 9),
              "325D-89|Omega| =", 325*count-89*G)
```
