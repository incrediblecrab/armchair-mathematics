```python
from math import comb, factorial
from collections import defaultdict
from functools import cache
import sympy as S

@cache
def stir(n, c):
    if c < 0 or c > n:
        return 0
    if n == 0:
        return int(c == 0)
    return c * stir(n-1, c) + stir(n-1, c-1)

def extensions(b, u, m):
    # u counts blocks lacking a coordinate hyperplane in the upper interval.
    N = defaultdict(int)
    for c in range(b):
        for v in range(min(c, u)+1):
            # No absorption: choose the v surviving unmarked singletons exactly.
            s = sum((-1)**j * comb(u-v, j) * stir(b-v-j, c-v-j)
                    for j in range(u-v+1))
            N[c, v] += comb(u, v) * s * m**(b-c)
        for z in range(1, b-c+1):
            choices = comb(b, z) - (u if z == 1 else 0)
            N[c, 0] += choices * stir(b-z, c) * m**(b-z-c)
    assert all(n >= 0 for n in N.values())
    assert N[0, 0] == 1
    assert sum(n for (c,v), n in N.items() if c == b-1) == comb(b,2)*m + b-u
    return {a:n for a,n in N.items() if n}

def compute(m):
    H = {(0,0): [1]}
    chi = {(0,0): [1]}
    for b in range(1, 10):
        for u in range(b):
            N = extensions(b, u, m)
            C = [0]*b + [1]
            P = [0]*b + [(-1)**b]
            for a,n in N.items():
                d = b-a[0]
                for i,y in enumerate(chi[a]):
                    C[i] -= n*y
                for i,y in enumerate(H[a]):
                    w = (-1)**d * n*y
                    for j in range(d+1):
                        P[i+j] -= w
            expected = [1]
            for e in [1+i*m for i in range(b-1)] + [1+(b-1)*m-u]:
                expected = [w-e*v for w,v in zip([0]+expected, expected+[0])]
            assert C == expected, (m,b,u,C,expected)
            assert P[-1] == 0 and P[:-1] == P[:-1][::-1]
            chi[b,u], H[b,u] = C, P[:-1]
    result = {}
    for k in (1,4,8):
        rem = H[9,9-k][:]
        g = []
        for i in range(5):
            g.append(rem[i])
            for j in range(9-2*i):
                rem[i+j] -= g[-1]*comb(8-2*i, j)
        assert not any(rem)
        result[k] = g
    return result

samples = {m:compute(m) for m in range(2,12)}
h,t = S.symbols("h t")  # h=m-2

def interpolate(vals):
    p = S.Poly(0,h,domain=S.QQ)
    basis = S.Poly(1,h,domain=S.QQ)
    for j in range(len(vals)):
        p += basis * S.Rational(vals[0], factorial(j))
        vals = [v-u for u,v in zip(vals, vals[1:])]
        basis *= S.Poly(h-j,h,domain=S.QQ)
    return p.set_domain(S.ZZ)

def summary(p):
    coeff = p.all_coeffs()
    return (p.degree(), sum(1 for c in coeff if c > 0),
            sum(1 for c in coeff if c < 0), p.eval(0), p.LC())

for k in (1,4,8):
    g = [interpolate([samples[m][k][i] for m in range(2,11)]) for i in range(5)]
    assert [p.eval(9) for p in g] == samples[11][k]
    e,d,c,b,a = g
    I = 12*a*e - 3*b*d + c**2
    J = 72*a*c*e + 9*b*c*d - 27*a*d**2 - 27*b**2*e - 2*c**3
    disc = (4*I**3-J**2).exquo_ground(27)
    Q = S.Poly.from_list(samples[2][k][::-1],t,domain=S.QQ)
    assert disc.eval(0) == Q.discriminant()
    chain = Q.sturm()
    signs_minus_inf = [int(S.sign(p.LC())) * (-1)**p.degree() for p in chain]
    signs_zero = [int(S.sign(p.eval(0))) for p in chain]
    print("k =",k," gamma(m=2) =",samples[2][k])
    print("Sturm at -inf, 0:", signs_minus_inf, signs_zero)
    print("degree, #positive, #negative, constant, leading in h=m-2:")
    for name,p in (("g0",e),("g4",a),("disc_t",disc)):
        print(name,summary(p))
        if p.eval(0) <= 0 or any(v < 0 for v in p.all_coeffs()):
            print("exception isolators h>=0:",p.intervals(inf=0,eps=S.Rational(1,1000)))
```
