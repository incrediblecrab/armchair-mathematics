```python
from functools import cache
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, q, s = ring("q,s", sp.ZZ)
zero, one = R.zero, R.one

@cache
def gaussian(n, k, wing):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    z = (q, s)[wing]
    return gaussian(n-1, k-1, wing) + z**k * gaussian(n-1, k, wing)

@cache
def wing_count(n, marked, k, wants_mark, wing):
    total = gaussian(n, k, wing)
    through = gaussian(n-1, k-1, wing) if marked else zero
    return through if wants_mark else total - through

def gamma(trunc):
    I, J = (4, 4) if trunc else (3, 4)
    top = (I, J, 1)
    def rank(T):
        i, j, c = T
        return 6 if T == top else i+j-c
    types = []
    for c in (0, 1):
        for i in range(c, I+c):
            for j in range(c, J+c):
                T = (i, j, c)
                if trunc and T != top and rank(T) > 5:
                    continue
                if not trunc and T == (1, 1, 1):
                    continue
                types.append(T)
    types.sort(key=rank)
    assert types[0] == (0, 0, 0) and types[-1] == top

    # K = (chi.rev).sgn = T^{-1} S, where T_ij = (-x)^d Z_ij
    # and S_ij = (-1)^d Z_ij. Thus H* = U^{-1} T, with
    # U_ij = (-1)^d (1+x+...+x^d) Z_ij. Compute the bottom row.
    F = {}
    for V in types:
        r = rank(V)
        f = [zero for _ in range(r+1)]
        h = [zero for _ in range(r+1)]
        if r == 0:
            f[0] = one
        i, j, c = V
        for W, fw in F.items():
            k, l, b = W
            d = r-rank(W)
            if d <= 0:
                continue
            z = wing_count(i, c, k, b, 0) * wing_count(j, c, l, b, 1)
            if not z:
                continue
            for a, coeff in enumerate(fw):
                v = (-1)**d * z * coeff
                for e in range(d+1):
                    f[a+e] = f[a+e] - v
                h[a+d] = h[a+d] + v
        F[V] = f
        if V == top:
            H = [a+b for a, b in zip(f, h)]
    assert H[6] == zero and H[:6] == H[:6][::-1]
    A = H[0]
    B = H[1] - 5*A
    C = H[2] - 10*A - 3*B
    return A, B, C

def substitute(p, a, b):
    return sum((v*a**i*b**j for (i,j), v in p.items()), 0)

def stats(p):
    return (len(p), sum(v < 0 for v in p.values()),
            min(p.values()), p.get((0,0), 0))

X = sp.Symbol("s")
for trunc in (False, True):
    name = "truncation" if trunc else "deletion"
    A, B, C = gamma(trunc)
    D = B*B - 4*A*C
    print("\n", name, flush=True)
    for i, j in [(2,2), (2,4), (4,2)]:
        print((i,j), "A,B,C,D =", tuple(substitute(p,i,j) for p in (A,B,C,D)))
    print("A,B,C in rows [q^i], each row ascending in s:")
    for label, p in zip("ABC", (A,B,C)):
        print(label, [[p.get((i,j),0) for j in range(p.degree(s)+1)]
                      for i in range(p.degree(q)+1)])
    print("D: terms, negative coefficients, minimum stored coefficient, constant")
    regions = [("whole q,s>=2", q+2, s+2),
               ("s>=q>=2", q+2, q+s+2),
               ("q>=s>=2", q+s+2, s+2)]
    for label, a, b in regions:
        print(label, stats(substitute(D,a,b)))
    for i in ([2,4,8,16,64,256] if trunc else [2,3,4,5,8,16,64,257]):
        coeff = [sum(v*i**a for (a,b),v in D.items() if b == k)
                 for k in range(D.degree(s)+1)]
        p = sp.Poly.from_list(coeff[::-1], gens=X)
        roots = p.intervals(inf=2, eps=sp.Rational(1,64))
        print("q =", i, "D(2) sign =", sp.sign(p.eval(2)),
              "root isolators on [2,infinity) =", roots)
        if roots or p.eval(2) < 0:
            candidates = ([2**b for b in range(1,81)] if trunc else
                          sorted({int(p0)**b for p0 in sp.primerange(2,1000)
                                  for b in range(1,21)}))
            for j in candidates:
                if p.eval(j) < 0:
                    print("WITNESS", name, i, j,
                          tuple(substitute(g,i,j) for g in (A,B,C,D)))
                    break
```

