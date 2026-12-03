```python
from math import comb, factorial
from functools import cache
import sympy as S

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

@cache
def extract(B, F, E, R, e):
    # [s^R v^e] (v+s)^B (1+vs)^F / (1-s^2)^E
    if R < 0 or e < 0 or (R-B+e) % 2:
        return 0
    q = (R-B+e)//2
    return sum(C(B, e-m)*C(F, m)*C(q-m+E-1, E-1)
               for m in range(max(0, e-B), min(F, e, q)+1))

@cache
def prefix(h, k, b):
    # [x^(2h+1-2k) y^b z^(2k-b)] B_(2h) x
    v = C(2*h-k, k-1)*extract(k, k, 2*k, 2*h-k, b)
    assert v % k == 0
    return v//k

@cache
def kernel(beta, u, k, b):
    D = 6+beta
    l = D-k
    B, F, E, R = b+l, 2*k-b+l, 2*D, 2*u+beta-l
    ab = []
    for j in range(4):
        e = 2*j+beta
        A = extract(B, F, E, R, e)
        if l == 0:
            ab.append((0, A))
        else:
            V = 4*k*extract(B, F, E+1, R-2, e)
            if b:
                V += b*extract(B-1, F, E, R-1, e)
            if 2*k-b:
                V += (2*k-b)*extract(B, F-1, E, R-1, e-1)
            ab.append((A, V))
    return ab

def row(h, u, beta):
    p, r, D = 2*h, 2*u+beta, 6+beta
    assert r >= 1 and h+u >= 6
    f = [0]*4
    for k in range(1, min(h, D)+1):
        a, l = p+1-2*k, D-k
        m = C(r+a-l-1, l-1) if l else 1
        for b in range(0, 2*k+1, 2):
            c = prefix(h, k, b)
            for j, (A, V) in enumerate(kernel(beta, u, k, b)):
                T = m*(a*A+V)
                assert T % max(1, l) == 0
                f[j] += c*(T//max(1, l))
    g = []
    for j in range(4):
        g.append(f[j]-sum(g[s]*C(6-2*s, j-s) for s in range(j)))
    return tuple(g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d

def sturm(g):
    t = S.symbols('t')
    P = S.Poly(sum(a*t**j*(1+t)**(6-2*j) for j,a in enumerate(g)), t)
    if P.is_zero:
        return "zero row"
    Q = P.sqf_part()
    seq = Q.sturm()
    def variations(signs):
        v = [S.sign(s) for s in signs if s]
        return sum(a != b for a,b in zip(v,v[1:]))
    minus = variations([(-1)**p.degree()*p.LC() for p in seq])
    plus = variations([p.LC() for p in seq])
    return (P.all_coeffs()[::-1], Q.degree(), minus, plus, Q.degree()-minus+plus)

def diff(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v, v[1:])]
    return out

lam = S.symbols('lambda', positive=True)
for beta in (0, 1):
    D = 6+beta
    # Prefix degrees in h <= 3k-2. At l=D-k>0 the suffix
    # has degrees <= l in h and <= 2D+l-1 in u. At l=0
    # its degrees are <= 0 and <= 2D-1 respectively.
    L = 4*(3*D-2)
    g = row(2, 8, beta)
    print("sample (p,r), i, gamma, (row, sqf degree, V-, V+, deficit):",
          (4,16+beta), 4, g, sturm(g), flush=True)
    for h0 in range(1, D+1):
        quad = h0 == D
        u0 = max(1-beta, 6-h0)
        nx = L+2 if quad else 1
        data = []
        exceptions = 0
        for h in range(h0, h0+nx):
            rr = []
            for u in range(u0, u0+L+2):
                g = row(h, u, beta)
                d = disc(g)
                if min(*g, d) <= 0:
                    exceptions += 1
                    if exceptions <= 2:
                        print("exception:", (2*h,2*u+beta), h+u-6,
                              g, d, sturm(g), flush=True)
                rr.append((*g, d))
            data.append(rr)
        cert = []
        for f in range(5):
            mat = [diff([v[f] for v in rr]) for rr in data]
            if quad:
                mat = list(map(list,zip(*(diff(list(col)) for col in zip(*mat)))))
            assert all(rr[-1] == 0 for rr in mat)
            if quad:
                assert not any(mat[-1])
            terms = {(i,j):a for i,rr in enumerate(mat) for j,a in enumerate(rr) if a}
            cert.append((sum(a>0 for a in terms.values()),
                         sum(a<0 for a in terms.values()), mat[0][0]))
            if quad:
                W = max(i+3*j for i,j in terms)
                top = sum(S.Rational(a, factorial(i)*factorial(j))*lam**j
                          for (i,j),a in terms.items() if i+3*j == W)
                print("crossover beta, field, h-exponent, factored LC:",
                      beta, ("g0","g1","g2","g3","disc")[f], W, S.factor(top), flush=True)
        print("domain beta,h0,u0,quadrant:", beta,h0,u0,quad,
              "Newton (positive,negative) for [g0,g1,g2,g3,disc]:",
              [q[:2] for q in cert], "constants positive:", all(q[2]>0 for q in cert),
              "disc constant:", cert[-1][2], "grid exceptions:", exceptions, flush=True)
```
