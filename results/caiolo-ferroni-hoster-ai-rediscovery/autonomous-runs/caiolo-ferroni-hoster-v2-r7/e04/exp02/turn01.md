```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
import sympy as sp
from sympy.polys.rings import ring

R, q = ring("q", sp.ZZ)
zero, one = R.zero, R.one

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1) + q**k * gaussian(n-1, k)

# Proper flats are (U,S), dim(U)+|S| <= 8, U <= F_q^9, S <= [m].
# fixed[T][b] counts flags with rank mask T ending at ONE specified
# flat of rank k=max(T) and Boolean size b. The empty flag ends at bottom.
fixed = [[one]]
flags = [[one] + [zero]*8]
for T in range(1, 256):
    k = T.bit_length()
    prev = T ^ (1 << (k-1))
    h = prev.bit_length()
    row = []
    for b in range(k+1):
        a = k-b
        row.append(sum((comb(b,c) * gaussian(a,h-c) * fixed[prev][c]
                        for c in range(min(b,h)+1)), zero))
    fixed.append(row)
    # Column b is the coefficient of binom(m,b).
    flags.append([gaussian(9,k-b)*row[b] for b in range(k+1)]
                 + [zero]*(8-k))

# Theorem 4.9: Boolean Mobius inversion of flag counts, then stable complements.
beta = [row[:] for row in flags]
for i in range(8):
    for T in range(256):
        if T & (1 << i):
            beta[T] = [a-b for a,b in zip(beta[T], beta[T ^ (1 << i)])]
gamma = [[zero]*9 for _ in range(5)]
for S in range(128):
    if not S & (S << 1):
        j = S.bit_count()
        gamma[j] = [a+b for a,b in zip(gamma[j], beta[255 ^ S])]

L, t = sp.symbols("L t", positive=True), sp.Symbol("t")
lam = L[0]
exponents, constants = [], []
for j, row in enumerate(gamma):
    e = max(int(p.degree()) + 2*b for b,p in enumerate(row) if p)
    top = {b: int(p[(e-2*b,)]) for b,p in enumerate(row)
           if p and int(p.degree()) + 2*b == e}
    C = sum(v*lam**b/factorial(b) for b,v in top.items())
    exponents.append(e)
    constants.append(C)
    print("gamma", j, "weighted degree", e, "leading binomial columns", top,
          "limit", sp.factor(C))

def edge(scale):
    e = max(d+scale*j for j,d in enumerate(exponents))
    return e, sp.expand(sum(c*t**j for j,(d,c) in
                            enumerate(zip(exponents,constants)) if d+scale*j == e))

for scale in (0,1):
    e, P = edge(scale)
    print("t=q^%d*z: normalization q^%d; limit:" % (scale,e), sp.factor(P))
    Q = sp.cancel(P / (lam if scale == 0 else lam**2*t**2/2))
    print("normalized quadratic:", Q, "discriminant:", sp.expand(sp.discriminant(Q,t)))
    if scale == 0:
        a,b,c = [Q.coeff(t,i) for i in range(3)] if Q.is_Add else [
            sp.Poly(Q,t).nth(i) for i in range(3)]
        ratio = sp.factor(b**2/(4*a*c))
        print("R - 14/5:", sp.factor(ratio-sp.Rational(14,5)))

@cache
def at_q(Q):
    return [[sum(int(v)*Q**d for (d,),v in p.items()) for p in row]
            for row in gamma]

def finite(Q,m):
    coeff = [sum(comb(m,b)*v for b,v in enumerate(row) if b <= m)
             for row in at_q(Q)]
    return sp.Poly.from_list(coeff[::-1], t, domain=sp.ZZ)

def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a,b in zip(s,s[1:]))

counts = {}
for Q in (2,3,4,5,7,8,9,16,25,49,64):
    for l in (Fraction(1,4), Fraction(1), Fraction(14,5), Fraction(10)):
        m = int(l*Q**2)
        P = finite(Q,m)
        sq = P.sqf_part()
        st = sq.sturm()
        result = (P.degree(), sq.degree(),
                  variations([sp.sign(s.LC())*(-1)**s.degree() for s in st]),
                  variations([sp.sign(s.eval(0)) for s in st]))
        counts[result] = counts.get(result,0)+1
        if result != (4,4,4,0):
            print("exception:", Q,m,result,P.all_coeffs())
print("finite controls (degree, square-free degree, V(-inf), V(0)):", counts)

P = finite(5,70)
print("(q,m)=(5,70) ascending gamma:", P.all_coeffs()[::-1])
print("exact isolating intervals:", P.intervals())
```
