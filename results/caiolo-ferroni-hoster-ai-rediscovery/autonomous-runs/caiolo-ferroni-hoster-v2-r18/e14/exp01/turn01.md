```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp

q = 16
spikes = [v for i in range(6) for v in (1 << i, 63 ^ (1 << i))]

# Encode a binary subspace by the bitset of its vectors, including zero.
spaces = {1}
for v in spikes:
    def extend(U):
        V, bits = U, U
        while bits:
            bit = bits & -bits
            V |= 1 << ((bit.bit_length() - 1) ^ v)
            bits -= bit
        return V
    spaces |= {extend(U) for U in spaces}

def dim(U):
    return U.bit_count().bit_length() - 1

pencils = (5, 2, 2)
blocks = [i for i, size in enumerate(pencils) for _ in range(size)]
hyp = []
for i, size in enumerate(pencils):
    for s in range(size):
        # On binary vectors, a nonunit slope requires both entries zero.
        hyp.append(sum(1 << v for v in range(64)
                       if ((v >> (2*i)) & 3) in ((0, 3) if s == 0 else (0,))))
containers = {U: sum(1 << l for l, H in enumerate(hyp) if U & H == U)
              for U in spaces}
bad = [[U for U in spaces if containers[U] and dim(U) == r] for r in range(6)]
print("bad projections, dimensions 0..5:", list(map(len, bad)))

@cache
def gauss(n, r):
    if not 0 <= r <= n:
        return 0
    if r in (0, n):
        return 1
    return gauss(n-1, r-1) + q**r * gauss(n-1, r)

codim = [sum(min(2, sum((J >> l) & 1 for l, i in enumerate(blocks) if i == b))
             for b in range(3)) for J in range(512)]

@cache
def first_good(mask, r, s):
    J, total = mask, 0
    while True:
        total += (-1)**J.bit_count() * gauss(6-codim[J]-r, s-r)
        if not J:
            assert total >= 0
            return total
        J = (J-1) & mask

@cache
def bad_prefix(dims):
    if not dims:
        return {1: 1}
    prev = bad_prefix(dims[:-1])
    return {V: n for V in bad[dims[-1]]
            if (n := sum(c for U, c in prev.items() if U & V == U))}

@cache
def projected_counts(dims):
    # Entry b counts flags whose last selected bad projection has dimension b.
    out = Counter()
    for i in range(len(dims)+1):
        p = dims[i-1] if i else 0
        prefix = bad_prefix(dims[:i])
        if i == len(dims):
            out[p] += sum(prefix.values())
        else:
            s = dims[i]
            n = sum(c * first_good(containers[U], p, s) for U, c in prefix.items())
            for a, b in zip(dims[i:], dims[i+1:]):
                n *= gauss(6-a, b-a)
            out[p] += n
    return out

@cache
def flags(mask):
    rr = tuple(r for r in range(1, 6) if mask & (1 << (r-1)))
    out = Counter()
    for t in range(len(rr)+1):
        d = rr[t-1] if t else 0
        seq = rr[:t] + tuple(r-1 for r in rr[t:])
        # At the graph/apex boundary equality of projections is allowed.
        assert list(seq) == sorted(seq)
        dims = tuple(sorted(set(seq) - {0}))
        for lastbad, n in projected_counts(dims).items():
            b = min(lastbad, d)
            out[d-b, b] += n
    return out

assert flags(1) == Counter({(0,0): 1, (0,1): 12, (1,0): 607500})

def add_scaled(dst, src, scale):
    for ij, c in src.items():
        dst[ij] += scale*c

# H*=T^{-1}Z(-x). For a proper-rank chain, combine the two terms
# in which the T^{-1} chain does or does not end at the top.
def times_ones(a, length):
    z = [0]*(len(a)+length-1)
    for i, c in enumerate(a):
        for j in range(length):
            z[i+j] += c
    return z

h = [Counter() for _ in range(6)]
for mask in range(32):
    rr = [0] + [r for r in range(1,6) if mask & (1 << (r-1))]
    w = [(-1)**len(rr)]
    for a, b in zip(rr, rr[1:]):
        w = times_ones(w, b-a+1)
    w = times_ones(w, 6-rr[-1])
    for i, c in enumerate(w):
        add_scaled(h[i], flags(mask), c)
assert h == h[::-1]
A, B, C = h[0].copy(), h[1].copy(), h[2].copy()
add_scaled(B, h[0], -5)
add_scaled(C, h[1], -3)
add_scaled(C, h[0], 5)

# Independent transformation of all flag counts by Theorem 4.9.
g = [Counter() for _ in range(3)]
for S in range(16):
    if S & (S << 1):
        continue
    T = 31 ^ S
    for R in range(32):
        if R & T == R:
            add_scaled(g[S.bit_count()], flags(R), (-1)**(T.bit_count()-R.bit_count()))
assert g == [A, B, C]

def mul(f, g):
    out = Counter()
    for (i,j), a in f.items():
        for (u,v), b in g.items():
            out[i+u,j+v] += a*b
    return out

B2 = mul(B,B)
D = B2.copy()
add_scaled(D, mul(A,C), -4)
def ev(f, Q, m):
    return sum(c*Q**i*m**j for (i,j), c in f.items())

X = sp.Symbol("Q")
def m1(f):
    return sp.Poly.from_dict({(i,): sum(c for (u,v),c in f.items() if u == i)
                              for i in range(1+max(u for u,v in f))}, X)
print("A,B,C at m=1, ascending Q coefficients:")
for f in (A,B,C):
    print(m1(f).all_coeffs()[::-1])
print("Delta(Q,1), all real isolators with multiplicities:",
      m1(D).intervals(eps=sp.Rational(1,10000)))
print("Delta(16,1):", ev(D,16,1))
print("k=1: j, A,B,C, Delta/B^2")
for j in range(5):
    m = 2**j
    print(j, *(ev(f,16,m) for f in (A,B,C)), Fraction(ev(D,16,m),ev(B2,16,m)))

# Positivity certificates on unbounded regions. For m=1,2,4,8 use
# Q=16+u. For m>=16 use m=16+v, Q=m+u, with u,v nonnegative.
def shifted(f, small):
    out = Counter()
    for (i,j), c in f.items():
        for u in range(i+1):
            if small is not None:
                out[u,0] += c*comb(i,u)*16**(i-u)*small**j
            else:
                n = i-u+j
                for v in range(n+1):
                    out[u,v] += c*comb(i,u)*comb(n,v)*16**(n-v)
    return {p:c for p,c in out.items() if c}

for small in (1,2,4,8,None):
    shifted_all = [shifted(f,small) for f in (A,B,C,D,B2)]
    print("region", small, "minimum nonzero coefficients A,B,C,D:",
          [min(f.values()) for f in shifted_all[:4]])
    d, b2 = shifted_all[3:]
    if all(c > 0 for c in b2.values()) and all(c >= 0 for c in d.values()):
        print("certified lower bound on Delta/B^2:",
              min(Fraction(d.get(p,0),c) for p,c in b2.items()))

best = None
for k in range(1,33):
    Q = 16**k
    for j in range(4*k+1):
        m = 2**j
        z = Fraction(ev(D,Q,m),ev(B2,Q,m))
        if best is None or z < best[0]:
            best = z,k,j
print("minimum for k<=32: (k,j), exact ratio:", best[1:], best[0])
print("bivariate reconstruction: (Q degree, m degree): (A,B,C) coefficient")
for ij in sorted(set(A)|set(B)|set(C)):
    v = tuple(f[ij] for f in (A,B,C))
    if any(v):
        print(ij, v)
```
