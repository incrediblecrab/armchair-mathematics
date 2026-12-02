```python
from functools import cache
from sympy import ZZ, Poly, symbols
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
one, zero = R.one, R.zero
t = symbols("t")

def geometry(rank, q, affine=False):
    G = [[one]]
    for i in range(1, rank + 1):
        p = G[-1]
        G.append([one] + [p[k-1] + q**k * p[k] for k in range(1, i)] + [one])
    if not affine:
        return G
    return [[one] + [q**(i-k) * G[i-1][k-1] for k in range(1, i+1)]
            for i in range(rank+1)]

def flag_gamma(A, B):
    a, b = len(A)-1, len(B)-1
    r = a+b
    @cache
    def flags(i, j, mask):
        if not mask:
            return one
        k = mask.bit_length()
        lower = mask ^ (1 << (k-1))
        return sum((A[i][h] * B[j][k-h] * flags(h, k-h, lower)
                    for h in range(max(0, k-j), min(i, k)+1)), zero)
    beta = [flags(a, b, m) for m in range(1 << (r-1))]
    for bit in (1 << j for j in range(r-1)):
        for m in range(len(beta)):
            if m & bit:
                beta[m] = beta[m] - beta[m ^ bit]
    g = [zero for _ in range((r-1)//2+1)]
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            k = s.bit_count()
            g[k] = g[k] + beta[(len(beta)-1) ^ s]
    return g

def discriminant_multiple(g):
    if len(g) == 4:
        d,c,b,a = g
        return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    e,d,c,b,a = g
    I = 12*a*e - 3*b*d + c*c
    J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    return 4*I**3 - J**2  # 27 times the discriminant

def stats(p):
    terms = list(p.items())
    if not terms:
        return "zero"
    negatives = [(m,int(c)) for m,c in terms if c < 0]
    return dict(bidegree=tuple(max(m[i] for m,c in terms) for i in (0,1)),
                terms=len(terms), negative=len(negatives),
                minimum=int(min(c for m,c in terms)), constant=int(p.get((0,0),0)),
                first_negative=min(negatives) if negatives else None)

def variations(s):
    s = [w for w in s if w]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm_sample(g):
    coeff = [int(p.get((0,0),0)) for p in g]
    P = Poly.from_list(coeff[::-1], t, domain=ZZ)
    S = P.sqf_part()
    chain = S.sturm()
    def sign(a):
        return 1 if a > 0 else (-1 if a < 0 else 0)
    left = [sign(p.LC()) * (-1)**p.degree() for p in chain]
    right = [sign(p.eval(0)) for p in chain]
    return coeff, S.degree(), left, right, (variations(left), variations(right))

q, s = u+2, v+2
line = [[one], [one,one], [one,s,one]]
for name,A,B in [
    ("PG(2,q) + PG(3,s)", geometry(3,q), geometry(4,s)),
    ("PG(6,q) + U(2,n)", geometry(7,q), line),
    ("AG(6,q) + U(2,n)", geometry(7,q,True), line),
]:
    g = flag_gamma(A,B)
    D = discriminant_multiple(g)
    print(name, flush=True)
    print("sample at (2,2): gamma ascending, sqf degree, Sturm signs at -inf and 0, variations:",
          sturm_sample(g))
    print("shifted gamma coefficient minima:", [int(min(p.values())) for p in g])
    print("shifted discriminant (times 27 for quartics):", stats(D), flush=True)
```
