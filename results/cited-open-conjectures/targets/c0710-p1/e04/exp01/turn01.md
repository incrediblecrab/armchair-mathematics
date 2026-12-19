```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

def H(k):
    s = 3*k - 1 - k % 2
    return (s*s - 1)//24

lo, hi = 1 - H(64), H(64) - 1
width = hi - lo + 1
full = (1 << width) - 1
assert (lo, hi) == (-1519, 1519)

# Bit h represents offset lo+h. A modular nonsquare rules it out exactly.
sieves = []
for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
          59, 61, 67, 71, 73, 79, 83, 89, 97):
    qr = {x*x % p for x in range(1, p)}
    period = (1 << p) - 1
    repeat = ((1 << (p*((width+p-1)//p))) - 1)//period
    masks = []
    for square_class in (False, True):
        base = sum(1 << x for x in range(p)
                   if x == 0 or ((x in qr) == square_class))
        masks.append([
            (((base >> c) | ((base << (p-c)) & period))*repeat) & full
            for c in range(p)
        ])
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    sieves.append((p, inv, [masks[x in qr] for x in range(p)]))

def scan(A, B):
    bits = full
    intercept = B + lo*A
    for p, inv, masks in sieves:
        r = A % p
        if r:  # When p divides A, all terms equal the known square B mod p.
            bits &= masks[r][(intercept % p)*inv[r] % p]
    hits = []
    while bits:
        bit = bits & -bits
        bits ^= bit
        j = lo + bit.bit_length() - 1
        z = B + j*A
        if z >= 0:
            w = isqrt(z)
            if w*w == z:
                hits.append((j, w))
    return hits

for A, B in ((24, 1), (120, 49), (120, 53**2), (1, 2000**2)):
    assert scan(A, B) == [
        (j, isqrt(B+j*A)) for j in range(lo, hi+1)
        if B+j*A >= 0 and isqrt(B+j*A)**2 == B+j*A
    ]

# x=C*t, y=C*Y give y^2=x^3+a2*x^2+a4*x+C^2.
def add(P, Q, a2, a4):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    z, v = Q
    if x == z:
        if y == -v:
            return None
        assert y == v
        d = (3*x*x + 2*a2*x + a4)/(2*y)
    else:
        d = (v-y)/(z-x)
    u = d*d - a2 - x - z
    return u, d*(x-u) - y

def multiples(P, a2, a4):
    table = {0: None}
    for h in range(1, 10):
        R = add(table[h-1], P, a2, a4)
        table[h] = R
        table[-h] = None if R is None else (R[0], -R[1])
    return table

# Opposite coefficient pairs have exactly the same t-coordinate.
coeff = {}
raw = 0
for base in (0, 1):
    for m in range(-4, 5):
        for n in range(-4+abs(m), 5-abs(m)):
            u, v = 2*m + (base == 0), 2*n + (base == 1)
            key = (u, v) if (u, v) > (0, 0) else (-u, -v)
            coeff.setdefault(key, (base, m, n))
            raw += 1
assert raw == 82

sources = (
    (24, 1, tuple(H(k) for k in range(1, 13))),
    (120, 49, (0, 1, 2, 4, 11, 15, 18, 23)),
)
tested = {}
hist = Counter()
quads = [0, 0]
spans = wins = 0
best_key = best = certificate = None

for src, (q, a, indices) in enumerate(sources):
    for quad in combinations(indices, 4):
        quads[src] += 1
        offsets = tuple(z-quad[0] for z in quad)
        _, i, j, l = offsets
        C, a2, a4 = i*j*l, i*j+i*l+j*l, i*j*l*(i+j+l)
        roots = [isqrt(a+q*z) for z in quad]
        assert all(w*w == a+q*z for w, z in zip(roots, quad))
        w = roots[0]
        P0 = F(0), F(C)
        Ps = F(C*q, w*w), F(C*prod(roots[1:]), w**3)
        x, y = Ps
        assert y*y == ((x+a2)*x+a4)*x+C*C
        M, S = multiples(P0, a2, a4), multiples(Ps, a2, a4)
        local = set()
        for (u, v), origin in coeff.items():
            R = add(M[u], S[v], a2, a4)
            if R is None or R[0] <= 0:
                continue
            t = R[0]/C
            A, B = t.numerator, t.denominator
            if A <= 262144 or (A, B) in local:
                continue
            local.add((A, B))
            if isqrt(B)**2 != B:
                continue
            if not all(isqrt(B+d*A)**2 == B+d*A for d in offsets):
                continue
            key = A, B
            if key in tested:
                tested[key] |= 1 << src
                continue
            tested[key] = 1 << src
            hits = scan(A, B)
            assert set(offsets) <= {d for d, _ in hits}
            hist[len(hits)] += 1
            for k in range(5, min(64, len(hits))+1):
                N = H(k)
                for h in range(len(hits)-k+1):
                    first = hits[h][0]
                    span = hits[h+k-1][0] - first
                    margin = span - N
                    spans += 1
                    score = (margin, A, B, k, first)
                    if best_key is None or score < best_key:
                        best_key = score
                        best = dict(margin=margin, k=k, H=N, span=span,
                                    A=A, B=B, signed_hits=hits[h:h+k],
                                    seed=(q, a, quad), base_m_n=origin)
                    if margin < 0:
                        wins += 1
                        if certificate is None:
                            start = B + first*A
                            witness = [(d-first, r) for d, r in hits[h:h+k]]
                            benchmark = [d for d in range(N)
                                         if isqrt(1+24*d)**2 == 1+24*d]
                            assert len(benchmark) == k-1
                            assert all(0 <= d < N and start+d*A == r*r
                                       for d, r in witness)
                            certificate = dict(N=N, q=A, a=start,
                                               indices_and_roots=witness,
                                               benchmark_indices=benchmark)

assert quads == [495, 70] and sum(hist.values()) == len(tested)
print("seed quadruples:", quads, "raw point expressions:", sum(quads)*raw)
print("distinct tested (A,B):", len(tested),
      "benchmark only / near-miss only / both:",
      [sum(flag == s for flag in tested.values()) for s in (1, 2, 3)])
print("distinct steps:", len({A for A, B in tested}),
      "distinct (step, residue):", len({(A, B % A) for A, B in tested}))
print("signed-window hit histogram:", sorted(hist.items()))
print("consecutive spans tested:", spans, "strict wins:", wins)
print("smallest span-H(k):", best)
print("counterexample certificate:", certificate)
```
