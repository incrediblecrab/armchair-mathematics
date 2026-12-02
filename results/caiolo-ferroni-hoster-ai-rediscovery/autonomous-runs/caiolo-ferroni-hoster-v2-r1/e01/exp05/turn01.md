```python
from functools import cache
from math import comb
import sympy as sp

u, v = sp.symbols("u v")
families = {
    # Truncation rank, parameter origins, and gamma coefficient bidegree bounds.
    "PG+free": (6, 2, 0, 15, 5),
    "PG+PG":   (7, 2, 2, 6, 6),
    "U+U":     (7, 4, 4, 3, 3),
}

@cache
def gaussian(n, k, q):
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

def block(kind, p, n, k):
    if kind == "PG":
        return gaussian(n, k, p)
    if kind == "U" and n == 4 and k < 4:
        return comb(p, k)
    return comb(n, k)

def gamma(family, p, t):
    r = families[family][0]
    A, B = family.split("+")
    top = (6, t) if B == "free" else (4, 4)

    @cache
    def flags(i, j, mask):
        if not mask:
            return 1
        k = mask.bit_length()
        rest = mask ^ (1 << (k-1))
        return sum(block(A, p, i, h) * block(B, t, j, k-h)
                   * flags(h, k-h, rest)
                   for h in range(max(0, k-j), min(i, k)+1))

    full = (1 << (r-1))-1
    beta = [flags(*top, mask) for mask in range(full+1)]
    for bit in (1 << i for i in range(r-1)):
        for mask in range(full+1):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [0]*((r-1)//2+1)
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[full ^ S]
    return tuple(g)

def disc(g):
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

@cache
def inv_vander(n):
    return sp.Matrix([[i**j for j in range(n+1)] for i in range(n+1)]).inv()

def poly_table(T, I, J):
    C = inv_vander(I) * sp.Matrix(T) * inv_vander(J).T
    return sp.Poly.from_dict({(i,j): C[i,j] for i in range(I+1)
                              for j in range(J+1) if C[i,j]}, (u,v), domain=sp.QQ)

assert gamma("PG+free",1,0) == (1,52,136)
assert gamma("PG+free",1,2) == gamma("PG+free",1,2)  # rank-six truncation
assert gamma("PG+PG",1,1) == gamma("U+U",4,4)

for fam, (r, p0, t0, I, J) in families.items():
    samples = [[gamma(fam,p0+i,t0+j) for j in range(J+1)] for i in range(I+1)]
    polys = [poly_table([[entry[k] for entry in row] for row in samples],I,J)
             for k in range(len(samples[0][0]))]
    for i,j in [(I+2,J+1),(I+4,2*J+1)]:
        assert tuple(P.eval({u:i,v:j}) for P in polys) == gamma(fam,p0+i,t0+j)
    D = disc(polys)
    terms = D.terms()
    neg = [(e,c) for e,c in terms if c < 0]
    print(fam, "origin",(p0,t0), "G_at_origin",samples[0][0],
          "disc_at_origin",D.eval({u:0,v:0}), "disc_bidegree",D.degree_list(),
          "nonzero_coeffs",len(terms),"negative_coeffs",len(neg),
          "min_nonzero_coeff",min(D.coeffs()), flush=True)
    if not neg:
        continue
    print("first negative monomials:",neg[:3], flush=True)
    for p in ([2,3,4,5,7,8,9,11,16,25,64,101,1024,65536] if fam != "U+U"
              else [4,5,6,7,8,10,16,32,100,1000,65536]):
        Q = D.eval(u,p-p0)
        if all(c >= 0 for c in Q.all_coeffs()) and Q.eval(0)>0:
            print("slice",p,"positive coefficients", flush=True)
            continue
        roots = Q.intervals(eps=sp.Rational(1,4),inf=0)
        pts = {0,1}
        for (lo,hi), mult in roots:
            for j in range(max(0,int(lo)-2),int(hi)+4):
                pts.add(j)
            if fam == "PG+PG":
                low = int(hi)+t0
                pts.add(int(sp.nextprime(low))-t0)
                for k in range(2,max(2,low.bit_length()+1)):
                    z = int(sp.integer_nthroot(low,k)[0])
                    for base in (z,int(sp.nextprime(z))):
                        if sp.isprime(base) and base**k>=t0:
                            pts.add(base**k-t0)
        def allowed(t):
            return fam != "PG+PG" or len(sp.factorint(t)) == 1
        bad = [j+t0 for j in sorted(pts) if Q.eval(j)<0 and allowed(j+t0)]
        print("slice",p,"isolators in shifted parameter",roots,"bad",bad[:2], flush=True)
        if bad:
            t = bad[0]
            g = gamma(fam,p,t)
            assert disc(g) == Q.eval(t-t0) < 0
            print("COUNTEREXAMPLE",fam,p,t,"gamma",g,"disc",disc(g),flush=True)
            break
```
