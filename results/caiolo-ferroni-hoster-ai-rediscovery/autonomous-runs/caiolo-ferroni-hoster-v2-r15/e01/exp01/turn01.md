```python
from math import comb
import sympy as S
from sympy.polys.rings import ring

R, u, v = ring("u,v", S.ZZ)
z = S.Symbol("z")

def gaussian(n, q):
    A = [[R.one]]
    for i in range(1, n + 1):
        A.append([R.one] + [A[i-1][j-1] + q**j * A[i-1][j]
                             for j in range(1, i)] + [R.one])
    return A

def gamma(n, k, r, q, s):
    A, C = gaussian(n, q), gaussian(k, s)
    top = (n, k)
    proper = sorted(((i, j) for i in range(n+1) for j in range(k+1)
                     if i+j < r), key=sum)
    F = {(0, 0): [R.one]}  # bottom row of T^{-1}
    for a, b in proper[1:] + [top]:
        rt = r if (a, b) == top else a+b
        f = [R.zero for _ in range(rt+1)]
        h = f.copy()
        for (i, j), row in F.items():
            if i > a or j > b:
                continue
            d = rt-i-j
            w = (-1)**d * A[a][i] * C[b][j]
            for e, c in enumerate(row):
                t = w*c
                for shift in range(d+1):
                    f[e+shift] = f[e+shift] - t
                if (a, b) == top:
                    h[e+d] = h[e+d] + t
        F[a, b] = f
    H = [c+t for c, t in zip(h, f)]  # bottom,top of T^{-1}B
    assert H.pop() == 0 and H == H[::-1]
    G = []
    for j in range((r-1)//2+1):
        G.append(H[j])
        for i in range(r-2*j):
            H[j+i] = H[j+i] - G[j]*comb(r-1-2*j, i)
    assert not any(H)
    return G

def discriminant(G):
    if len(G) == 4:
        d, c, b, a = G
        return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    e, d, c, b, a = G
    I = 12*a*e - 3*b*d + c*c
    J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    return 4*I**3 - J**2  # 27 times the quartic discriminant

def at(p, U, V):
    return sum(int(c)*U**i*V**j for (i, j), c in p.items())

def sturm_sample(G, U, V):
    g = [at(p, U, V) for p in G]
    P = S.Poly.from_list(g[::-1], z, domain=S.ZZ)
    Q = P.sqf_part()
    seq = Q.sturm()
    signs_lo = [int(S.sign(p.LC()))*(-1)**p.degree() for p in seq]
    signs_hi = [int(S.sign(p.eval(0))) for p in seq]
    def variations(a):
        b = [s for s in a if s]
        return sum(i != j for i, j in zip(b, b[1:]))
    return g, Q.degree(), variations(signs_lo)-variations(signs_hi), signs_lo, signs_hi

for name, n, k, r, s in [
    ("truncated PG(5,q) + line, q=2+u, m=2+v", 6, 2, 7, 2+v),
    ("PG(6,q) + line, q=2+u, m=2+v", 7, 2, 9, 2+v),
    ("truncated PG(3,q) + PG(3,s), q=2+u, s=q+v", 4, 4, 7, 2+u+v),
]:
    G = gamma(n, k, r, 2+u, s)
    D = discriminant(G)
    neg = sorted(exp for exp, c in D.items() if c < 0)
    print(name, flush=True)
    print("G ascending, squarefree degree, negative root count, Sturm signs at -inf and 0, at u=v=0:",
          sturm_sample(G, 0, 0))
    print("G coefficient polynomials all have positive constants and nonnegative coefficients:",
          all(at(p, 0, 0) > 0 and all(c >= 0 for c in p.values()) for p in G))
    print("discriminant: degrees in u,v; nonzero terms; negative terms; first negative exponents; constant:",
          max(i for i,j in D), max(j for i,j in D), len(D), len(neg), neg[:6], at(D, 0, 0), flush=True)
    if not neg and at(D, 0, 0) > 0:
        print("No discriminant-zero or negative interval anywhere in this parameter orthant.", flush=True)
        continue
    for q0 in (2, 3, 4, 5, 7, 8, 9, 16, 31, 64, 127, 256, 1024):
        coeff = {}
        for (i,j), c in D.items():
            coeff[j] = coeff.get(j, 0) + int(c)*(q0-2)**i
        P = S.Poly.from_dict({(j,): c for j,c in coeff.items()}, z, domain=S.ZZ)
        roots = P.intervals(inf=0, eps=S.Rational(1, 8))
        test = {0}
        for (a,b), mult in roots:
            test.update(range(max(0, int(S.floor(a))-1), int(S.ceiling(b))+2))
        failures = []
        for V in sorted(test):
            if k == 4 and len(S.factorint(q0+V)) != 1:
                continue
            cert = sturm_sample(G, q0-2, V)
            if cert[2] < cert[1]:
                failures.append((V, cert))
        print("q =", q0, "discriminant root isolators in v>=0:", roots,
              "admissible failures (v, certificate):", failures, flush=True)
```
