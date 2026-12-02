```python
from functools import cache
from itertools import combinations, permutations
from math import comb, gcd, prod
from fractions import Fraction
import sympy as sp

def gaussian(z):
    C = [[1]]
    for n in range(1, 6):
        p = C[-1]
        C.append([1] + [p[k-1] + z**k*p[k] for k in range(1, n)] + [1])
    return C

def flag_gamma(q, s):
    Q, S = gaussian(q), gaussian(s)

    @cache
    def flags(a, b, mask):
        if not mask:
            return 1
        k = mask.bit_length()
        rest = mask ^ (1 << (k-1))
        return sum(Q[a][i]*S[b][k-i]*flags(i, k-i, rest)
                   for i in range(max(0, k-b), min(k, a)+1))

    beta = [flags(5, 5, m) for m in range(256)]
    for k in range(8):
        bit = 1 << k
        for m in range(256):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    g = [0]*5
    for m in range(128):
        if not (m & (m << 1)):
            g[m.bit_count()] += beta[255 ^ m]
    flags.cache_clear()
    return g

def unpack(value, bits, stride, rows):
    width = bits//8
    half = 1 << (bits-1)
    count = stride*rows
    offset = int.from_bytes(half.to_bytes(width, 'little')*count, 'little')
    data = (value + offset).to_bytes(width*count, 'little')
    out = {}
    for k in range(count):
        c = int.from_bytes(data[k*width:(k+1)*width], 'little') - half
        if c:
            out[k % stride, k // stride] = c
    return out

# Each flag has bidegree <= (10,10): in either five-space the
# Gaussian degrees sum to at most binom(5,2). Its coefficient sum
# is its Boolean specialization, <= 10!. Thus 48-bit slots suffice
# even after the 256-term flag transform and 128-term stable-set sum.
B = 1 << 48
G = [unpack(v, 48, 11, 11) for v in flag_gamma(B, B**11)]
assert all(all(p.get((j, i)) == c for (i, j), c in p.items()) for p in G)

def evaluate(q, s):
    Q, S = [q**i for i in range(11)], [s**j for j in range(11)]
    return [sum(c*Q[i]*S[j] for (i, j), c in p.items()) for p in G]

def expand_H(g):
    return [sum(g[j]*comb(8-2*j, k-j) for j in range(5) if 0 <= k-j <= 8-2*j)
            for k in range(9)]

def kernel_H(q, s):
    Q, S = gaussian(q), gaussian(s)

    @cache
    def reduced(m, n, top):
        r = m+n-int(top)
        coeff = [0]*r
        for i in range(m+1):
            for j in range(n+1):
                if i+j < r:
                    coeff[i+j] += (Q[m][i]*S[n][j]*(-1)**(i+j)
                                   * q**comb(i, 2)*s**comb(j, 2))
        # The omitted degree-r Mobius coefficient is -sum(coeff).
        # Divide the sign-twisted reversed characteristic kernel by x-1.
        for k in range(1, r):
            coeff[k] += coeff[k-1]
        return [(-1)**(r+1)*v for v in coeff]

    H = {}
    for rank in range(8, -1, -1):
        for a in range(max(0, rank-5), min(rank, 5)+1):
            b = rank-a
            out = reduced(5-a, 5-b, True).copy()
            for (i, j), tail in H.items():
                if i < a or j < b:
                    continue
                count = Q[5-a][i-a]*S[5-b][j-b]
                for k, v in enumerate(reduced(i-a, j-b, False)):
                    for l, w in enumerate(tail):
                        out[k+l] += count*v*w
            H[a, b] = out
    return H[0, 0]

for q, s in [(2, 2), (3, 2), (1024, 3)]:
    g = evaluate(q, s)
    assert g == flag_gamma(q, s)
    assert expand_H(g) == kernel_H(q, s)
print("G(2,2), ascending:", evaluate(2, 2))
t = sp.symbols("t")
print("base root intervals:", sp.Poly.from_list(evaluate(2, 2)[::-1], t)
      .intervals(eps=sp.Rational(1, 100)))

subsets = [I for k in range(1, 5) for I in combinations(range(4), k)]
terms = {}
for I in subsets:
    terms[I] = [(p, (-1)**sum(p[i] > p[j] for i in range(len(p))
                              for j in range(i+1, len(p)))) for p in permutations(I)]

def hermite_minors(g):
    e, d, c, b, a = [z//gcd(*g) for z in g]
    assert a > 0
    # Use roots scaled by a so all Newton sums and determinants are integers.
    h = [1, b, a*c, a*a*d, a**3*e]
    P = [4]
    for k in range(1, 7):
        P.append(-sum(h[j]*P[k-j] for j in range(1, min(4, k-1)+1))
                 - (k*h[k] if k <= 4 else 0))
    for I in subsets:
        det = sum(sign*prod(P[i+j] for i, j in zip(I, p)) for p, sign in terms[I])
        yield I, det, a

orders = sorted({p**k for p in list(sp.primerange(2, 65)) for k in range(1, 7)
                 if p**k <= 64} | {2**16, 3**20, 2**64, 5**40, 2**128})
tested = zero = 0
for q in orders:
    for s in orders:
        if s > q:
            break
        tested += 1
        g = evaluate(q, s)
        for I, det, a in hermite_minors(g):
            if det < 0:
                H = kernel_H(q, s)
                assert H == expand_H(g) and g == flag_gamma(q, s)
                import sys
                sys.set_int_max_str_digits(0)
                print("COUNTEREXAMPLE q,s:", q, s, "G:", g, "H*:", H,
                      "Hermite indices:", I, "unscaled minor:",
                      Fraction(det, a**(2*sum(I))))
                raise SystemExit
            zero += det == 0
print("scan: orders, pairs, minors, zero minors:", len(orders), tested, 15*tested, zero)

def wedge(p):
    # q = u+(2+v), s = 2+v.
    D = {}
    for (i, j), c in p.items():
        for h in range(i+1):
            n = i+j-h
            for k in range(n+1):
                key = h, k
                D[key] = D.get(key, 0) + c*comb(i, h)*comb(n, k)*2**(n-k)
    return {key: c for key, c in D.items() if c}

def discriminant(polys, rows):
    # The quartic discriminant is homogeneous of degree six. Pack
    # bivariate polynomials with stride 61; the norm bound below
    # guarantees that signed coefficients cannot carry into neighbors.
    E, D, C, B, A = [sum(map(abs, p.values())) for p in polys]
    imax = 12*A*E + 3*B*D + C*C
    jmax = 72*A*C*E + 9*B*C*D + 27*A*D*D + 27*B*B*E + 2*C**3
    bits = 8*((((4*imax**3+jmax**2).bit_length()+2)+7)//8)
    e, d, c, b, a = [sum(v << (bits*(i+61*j)) for (i, j), v in p.items())
                     for p in polys]
    I = 12*a*e - 3*b*d + c*c
    J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    value, rem = divmod(4*I**3-J**2, 27)
    assert rem == 0
    return unpack(value, bits, 61, rows)

def stats(p):
    return dict(bidegree=(max(i for i, j in p), max(j for i, j in p)),
                total_degree=max(i+j for i, j in p), terms=len(p),
                negative=sum(c < 0 for c in p.values()), minimum=min(p.values()),
                constant=p.get((0, 0), 0))

W = list(map(wedge, G))
raw = discriminant(G, 61)
shifted = discriminant(W, 121)
base_disc = int(sp.discriminant(sp.Poly.from_list(evaluate(2, 2)[::-1], t)))
assert shifted[0, 0] == base_disc == sum(c*2**(i+j) for (i, j), c in raw.items())
print("raw discriminant:", stats(raw))
print("wedge discriminant:", stats(shifted))
print("wedge g0:", stats(W[0]))
print("wedge g4:", stats(W[4]))
```
