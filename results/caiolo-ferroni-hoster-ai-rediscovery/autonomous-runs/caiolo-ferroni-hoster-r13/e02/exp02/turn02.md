```python
from functools import cache
from itertools import product
from math import comb, prod
from collections import Counter
import sympy as sp

# Extend the same two-deletion profiles to all ambient n >= r at r=9,11.
# Compute H from the kernel independently of the flag-h calculation.
u, z = sp.symbols("u z")
U = sp.Poly(u, u, domain=sp.QQ)

@cache
def hypers(t):
    w, a, b, c = t
    out = {}
    if c:
        out[w-1, a-1, b-1, c-1] = ((1 << c)-1) << (w-c)
    for p, q in product(range(2), repeat=2):
        v = (((1 << (a-c))-1)**p * ((1 << (b-c))-1)**q
             * (1 << (w-a-b+c)) - (p == q == 0))
        if v:
            out[w-1, a-p, b-q, c] = v
    assert sum(out.values()) == (1 << w)-1
    return tuple(out.items())

@cache
def sub(t, k):
    if t[0] == k:
        return ((t, 1),)
    out = Counter()
    for h, m in hypers(t):
        for s, v in sub(h, k):
            out[s] += m*v
    div = (1 << (t[0]-k))-1
    assert all(v % div == 0 for v in out.values())
    return tuple((s, v//div) for s, v in out.items())

def flat(t):
    w, a, b, c = t
    return w == 0 or (max(a, b) < w and not (a == b == w-1 and c < a))

def add_band(out, row, last, mult):
    for i, v in enumerate(row):
        for h in range(last+1):
            out[i+h] += mult*v

# For weighted zeta Z put A_st=(-x)^d Z_st, B_st=(-1)^d Z_st.
# The twisted reverse kernel is A^{-1}B, so H*=D^{-1}A with
# D=(B-xA)/(1-x), D_st=(-1)^d Z_st (1+...+x^d).
@cache
def inverse_row(t):
    w = t[0]
    if w == 0:
        return (1,)
    out = [0]*(w+1)
    for k in range(w):
        d = w-k
        for s, m in sub(t, k):
            if flat(s):
                add_band(out, inverse_row(s), d, (-1)**(d+1)*m)
    assert out == out[::-1]
    return tuple(out)

def gamma_coords(h):
    R = len(h)-1
    h = h.copy()
    g = []
    for i in range(R//2+1):
        a = h[i]
        g.append(a)
        for j in range(R-2*i+1):
            h[i+j] -= a*comb(R-2*i, j)
    assert not any(h)
    return g

def uniform_gamma(r, bcod, delta):
    # C=A intersect B, m=dim(V/C), delta=codim(A+B).
    # In V/C the distinguished subspaces are disjoint.
    m = 2+bcod-delta
    quotient = (m, m-2, m-bcod, 0)
    R = r-1
    g = [0*U for _ in range(R//2+1)]
    Y = (1 << (r-m))*(1+U)  # 2^dim(C) at u=2^(n-r)-1
    for j in range(min(m,R)+1):
        for i in range(R-j+1):
            # For fixed projection P of dimension j, choose W intersect C
            # of dimension i and a map P -> C/(W intersect C).
            # Multiplicity = Gaussian(c,i)_2 * (2^c/2^i)^j.
            num = Y**j
            den = 1 << (i*j)
            for h in range(i):
                num *= Y-(1 << h)
                den *= (1 << i)-(1 << h)
            hpoly = [0]*(R+1)
            d = r-i-j
            for (_, a, b, c0), count in sub(quotient, j):
                assert c0 == 0
                t = (i+j, i+a, i+b, i)
                if flat(t):
                    # In D^{-1}A the x^d term cancels the last term
                    # from the inverse-row recurrence for the truncated top.
                    add_band(hpoly, inverse_row(t), d-1, (-1)**(d+1)*count)
            for l, v in enumerate(gamma_coords(hpoly)):
                if v:
                    g[l] += num.mul_ground(sp.Rational(v, den))
    return g

check10 = {
    0: (14415525755505,203241346259851,627499585317671,424978906433820,30217794912945),
    1: (16476395492025,225678099793302,682597586625006,457104089385460,32371982820900)
}
seps = {9: [0,-sp.Rational(1,5),-sp.Rational(2,3),-4],
        11: [0,-sp.Rational(1,8),-sp.Rational(1,3),-1,-4]}
sturm_counts = Counter()
for r, bcod, delta in product((9,11), (3,4), (0,1)):
    g = uniform_gamma(r, bcod, delta)
    if r == 9 and bcod == 3:
        assert tuple(p.eval(1) for p in g) == check10[delta]
    m = 2+bcod-delta
    for n in (10,11,12):
        if n < r or (n == 10 and bcod != 3):
            continue
        vals = [p.eval((1 << (n-r))-1) for p in g]
        assert all(v.is_Integer for v in vals)
        G = sp.Poly.from_list(vals[::-1], z, domain=sp.ZZ)
        if "results" in globals():
            assert G == results[((n,n-2,n-bcod,n-m),r)]
        Q = G.sqf_part()
        sturm_counts[r, G.degree(), Q.degree(), Q.count_roots(-sp.oo,0)] += 1
    tests = [sum((p.mul_ground((-1)**k * sp.Integer(s)**0 * s**j)
                  for j,p in enumerate(g)), 0*U)
             for k,s in enumerate(seps[r])] + [g[-1]]
    # Each entry: minimum coefficient after clearing denominators and
    # primitive normalization, including internal zeros. Positive entries
    # certify the alternating separator signs for every real u >= 0.
    mins = []
    for p in tests:
        prim = p.clear_denoms(convert=True)[1].primitive()[1]
        mins.append(min(prim.all_coeffs()))
    print("r,codB,delta", (r,bcod,delta), "degrees", [p.degree() for p in tests],
          "min signed primitive coefficients (separators then LC)", mins)
print("independent kernel (r,degree,sqf_degree,negative roots): counts", dict(sturm_counts))
```
