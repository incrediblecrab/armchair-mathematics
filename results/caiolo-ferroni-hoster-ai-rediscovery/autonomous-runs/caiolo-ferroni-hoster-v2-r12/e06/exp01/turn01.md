```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, gcd, isfinite
import numpy as np

@cache
def gauss(n, k, q):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gauss(n-1, k-1, q) + q**k * gauss(n-1, k, q)

@cache
def spanning(t, j, q):
    if j < t:
        return 0
    n = (q**t - 1) // (q-1)
    return comb(n, j) - sum(gauss(t, u, q)*spanning(u, j, q) for u in range(t))

@cache
def admissible(k, j, slack, q):
    return sum(gauss(k, t, q)*spanning(t, j, q)
               for t in range(max(0, j-slack+1), min(k, j)+1))

# Input and output coefficients are ascending. Multiply by -C_gap.
def inverse_term(f, gap):
    assert gap > 0
    sign = 1 if gap % 2 else -1
    v, running = [], 0
    for h in range(len(f)+gap):
        if h < len(f):
            running += f[h]
        if h > gap:
            running -= f[h-gap-1]
        v.append(sign*running)
    return tuple(v)

def add_scaled(dst, src, n, shift=0):
    for h, c in enumerate(src, shift):
        dst[h] += n*c

@cache
def lower_b(p, i, j):
    if i == j == 0:
        return (1,)
    out = [0]*(i+j+1)
    for u in range(i+1):
        for v in range(j+1):
            gap = i+j-u-v
            if gap:
                add_scaled(out, lower_term(p, u, v, gap),
                           gauss(i, u, p)*comb(j, v))
    return tuple(out)

@cache
def lower_term(p, i, j, gap):
    return inverse_term(lower_b(p, i, j), gap)

def sweep(a, p, q):
    # Upper[k] is the bottom row of C^{-1} at (E_M, G_k).
    upper = []
    for k in range(10):
        r = a+k
        inv, shifted, ranks = [0]*(r+1), [0]*(r+1), [0]*(r+1)
        ranks[r] = 1
        for i in range(a):
            for j in range(k+a-i):
                n = gauss(a, i, p)*admissible(k, j, a-i, q)
                if n:
                    gap = r-i-j
                    ranks[i+j] += n
                    add_scaled(inv, lower_term(p, i, j, gap), n)
                    add_scaled(shifted, lower_b(p, i, j), (-1)**gap*n, gap)
        for t, f in enumerate(upper):
            n, gap = gauss(k, t, q), k-t
            ranks[a+t] += n
            add_scaled(inv, inverse_term(f, gap), n)
            add_scaled(shifted, f, (-1)**gap*n, gap)
        upper.append(tuple(inv))
        if k >= 2:
            h = [v+w for v, w in zip(inv, shifted)]
            assert h.pop() == 0 and h == h[::-1] and h[0] > 0
            yield k, tuple(h), tuple(ranks)

# Independent small-case check: find flats by single-element rank increases.
# Compute chi from interval Mobius values, reverse, sign-twist, divide
# by x-1, then solve the defining reduced-kernel inversion down from the top.
def direct(a, b, p, q):
    def rank_table(d, field):
        if d == 2:
            n = field+1
            return n, [min(2, s.bit_count()) for s in range(1 << n)]
        assert field == 2
        n = 2**d-1
        table = []
        for mask in range(1 << n):
            span = {0}
            for h in range(n):
                if mask >> h & 1:
                    span |= {z ^ (h+1) for z in span}
            table.append(len(span).bit_length()-1)
        return n, table

    m, rm = rank_table(a, p)
    n, rn = rank_table(b, q)
    top = (1 << (m+n))-1
    rank = [min(rm[s & ((1 << m)-1)] + (s >> m).bit_count(), a+rn[s >> m])
            for s in range(top+1)]
    flats = sorted((s for s in range(top+1)
                    if all(rank[s] < rank[s | (1 << i)]
                           for i in range(m+n) if not (s >> i & 1))),
                   key=rank.__getitem__)
    H = {top: (1,)}
    for s in reversed(flats[:-1]):
        mu, out = {s: 1}, [0]*(a+b-rank[s])
        for t in flats:
            if t == s or s & t != s:
                continue
            d = rank[t]-rank[s]
            rev = [0]*d
            for v, mv in mu.items():
                if v & t == v:
                    rev[rank[v]-rank[s]] += mv
            mu[t] = -sum(rev)
            prefix = 0
            for l, c in enumerate(rev):
                prefix += c
                add_scaled(out, H[t], (-1)**(d+1)*prefix, l)
        H[s] = tuple(out)
    counts = Counter(rank[s] for s in flats)
    return H[0], tuple(counts[i] for i in range(a+b+1))

def reciprocal_gamma(h):
    n = len(h)-1
    g = []
    for k in range(n//2+1):
        g.append(h[k]-sum(c*comb(n-2*i, k-i) for i, c in enumerate(g)))
    return tuple(g)  # descending coefficients of Q

def primitive(f):
    g = gcd(*f)
    return [v//g for v in f]

def variations(vals):
    s = [1 if v > 0 else -1 for v in vals if v]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(f):
    # Positive pseudo-division multipliers preserve Euclidean remainder signs.
    f = primitive(f)
    d = len(f)-1
    seq = [f]
    if d:
        seq.append(primitive([v*(d-i) for i, v in enumerate(f[:-1])]))
    while len(seq[-1]) > 1:
        A, B = seq[-2][:], seq[-1]
        m, sign = abs(B[0]), 1 if B[0] > 0 else -1
        while len(A) >= len(B):
            c = sign*A[0]
            A = [m*A[i]-(c*B[i] if i < len(B) else 0)
                 for i in range(1, len(A))]
            while A and A[0] == 0:
                A.pop(0)
        if not A:
            break
        seq.append(primitive([-v for v in A]))
    return (variations([s[0]*(-1)**(len(s)-1) for s in seq]),
            variations([s[-1] for s in seq]),
            variations([s[0] for s in seq]), len(seq[-1])-1)

def at_negative(f, s):
    n, den = -s.numerator, s.denominator
    acc, scale = f[0], 1
    for c in f[1:]:
        scale *= den
        acc = n*acc + c*scale
    return (acc > 0)-(acc < 0)

def root_brackets(f):
    # Floating point only proposes cuts. Opposite exact integer signs in
    # d disjoint intervals certify that they isolate all d roots.
    roots = np.roots([v/max(map(abs, f)) for v in f])
    if any(not isfinite(z.real) or z.real >= 0 or z.imag != 0 for z in roots):
        return None
    guesses = sorted(Fraction.from_float(float(-z.real)) for z in roots)
    for bits in (32, 26, 20, 14):
        K = 1 << bits
        cuts = [(v*(K-1)/K, v*(K+1)/K) for v in guesses]
        if (all(u < v for (_, u), (v, _) in zip(cuts, cuts[1:]))
            and all(at_negative(f, l)*at_negative(f, u) == -1 for l, u in cuts)):
            return cuts
    return None

def exception_certificate(f):
    import sympy as sp
    y = sp.Symbol("y")
    factors = sp.Poly.from_list(f, gens=y, domain=sp.ZZ).sqf_list()[1]
    cert, bad = [], False
    for poly, mult in factors:
        cs = list(map(int, poly.all_coeffs()))
        zero = int(cs[-1] == 0)
        if zero:
            cs.pop()
        vm, v0, vp, gd = sturm(cs)
        neg, pos = vm-v0, v0-vp
        nonreal = len(cs)-1-neg-pos
        cert.append((tuple(poly.all_coeffs()), mult, neg, zero, pos, nonreal,
                     (vm, v0, vp), gd))
        bad |= bool(pos or nonreal)
    return bad, cert

checks = {}
for key in [(2, 3, 2, 2), (3, 2, 2, 2), (2, 2, 2, 4), (2, 2, 4, 2)]:
    checks[key] = direct(*key)

hist = Counter()
closest_lo = closest_hi = witness = None
missed_brackets = exceptional = 0
for a in range(2, 10):
    for u in range(1, 9):
        for v in range(1, 9):
            p, q = 2**u, 2**v
            for b, h, ranks in sweep(a, p, q):
                key = (a, b, p, q)
                Q = reciprocal_gamma(h)
                d = len(Q)-1
                if key in checks:
                    assert (h, ranks) == checks.pop(key), key
                    print("DIRECT MATCH", key, "rank counts", ranks, "H asc", h,
                          "Q desc", Q, flush=True)
                result = sturm(Q)
                hist[d, result] += 1
                if result != (d, 0, 0, 0) or Q[-1] <= 0:
                    bad, cert = exception_certificate(Q)
                    print("EXCEPTION", key, "H asc", h, "Q desc", Q,
                          "square-free factors and root counts", cert, flush=True)
                    if bad:
                        raise SystemExit("Certified counterexample")
                    exceptional += 1
                elif d >= 2:
                    cuts = root_brackets(Q)
                    if cuts is None:
                        missed_brackets += 1
                    else:
                        for i, ((l, u1), (v1, w)) in enumerate(zip(cuts, cuts[1:])):
                            lo, hi = v1/u1, w/l
                            if closest_lo is None or lo < closest_lo:
                                closest_lo = lo
                            if closest_hi is None or hi < closest_hi:
                                closest_hi, witness = hi, (key, i+1, (l, u1), (v1, w))
    print("finished a =", a, "cumulative cases", sum(hist.values()), flush=True)

assert not checks and sum(hist.values()) == 4096
print("degree, (Vminus,Vzero,Vplus,gcd degree), cases:", sorted(hist.items()))
print("Non-counterexample exceptions:", exceptional, "missing auxiliary brackets:", missed_brackets)
if closest_lo is not None:
    K = 10**6
    print("Minimum adjacent |Q-root| ratio over bracketed cases is between",
          (closest_lo*K).__floor__(), "and", (closest_hi*K).__ceil__(), "in millionths")
    print("Upper-bound witness (parameters, pair index from smallest magnitude, exact brackets):",
          witness)
```
