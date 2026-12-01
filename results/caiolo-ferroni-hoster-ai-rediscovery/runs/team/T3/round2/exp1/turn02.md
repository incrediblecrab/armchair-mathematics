```python
from functools import cache
from math import comb
import sympy as sp

m = sp.Symbol("m")
# SymPy factorial keeps even the empty-product (j=0) basis element exact.
basis = [sp.Poly(sp.ff(m, j)/sp.factorial(j), m, domain=sp.QQ) for j in range(6)]

@cache
def gauss(n, k, q):
    if not 0 <= k <= n:
        return 0
    if k == 0:
        return 1
    return gauss(n-1, k-1, q) + q**k * gauss(n-1, k, q)

def gamma(q, M):
    f = [0]*32
    def extend(mask, d, j, count):
        f[mask] += count
        for r in range(d+j+1, 6):
            for k in range(j, min(M, r-d)+1):
                e = r-k
                old = gauss(6-d, e-d, q) - int(d == 0 and e == 1)
                extend(mask | (1 << (r-1)), e, k, count*old*comb(M-j, k-j))
    extend(0, 0, 0, 1)
    for i in range(5):
        for mask in range(32):
            if mask & (1 << i):
                f[mask] -= f[mask ^ (1 << i)]
    return tuple(sum(f[31 ^ S] for S in range(16)
                     if not (S & (S << 1)) and S.bit_count() == k)
                 for k in range(3))

def mobius_chow(q, M):
    # Compress incidence matrices by summing over upper flats of each type.
    types = [(d, r-d, p) for r in range(6) for d in range(r+1)
             if r-d <= M for p in ([0, 1] if d >= 2 else [0])]
    ranks = [d+j for d,j,p in types] + [6]
    n = len(ranks)
    Z = [[0]*n for _ in ranks]
    for i,(d,j,p) in enumerate(types):
        for h,(e,k,u) in enumerate(types):
            if e < d or k < j:
                continue
            total = gauss(6-d, e-d, q)
            through_p = total if p else gauss(5-d, e-d-1, q)
            Z[i][h] = comb(M-j, k-j)*(through_p if u else total-through_p)
    for row in Z:
        row[-1] = 1
    assert all(Z[i][i] == 1 for i in range(n))
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    for j in range(1, n):
        for i in range(j):
            U[i][j] = -sum(U[i][k]*Z[k][j] for k in range(i,j))
    # Thm 4.1 grouped by last step; overall sign is (-1)^6.
    H = []
    for j in range(n):
        v = [U[0][j]] + [0]*5
        for i in range(j):
            for shift in range(1, ranks[j]-ranks[i]):
                for h in range(6-shift):
                    v[h+shift] += H[i][h]*U[i][j]
        H.append(v)
    return tuple(H[-1])

def expanded(a,b,c):
    return (a, 5*a+b, 10*a+3*b+c, 10*a+3*b+c, 5*a+b, a)

for q in (11,31,127):
    grid = [gamma(q,n) for n in range(6)]
    C, row = [], grid
    while row:
        C.append(row[0])
        row = [tuple(y-x for x,y in zip(u,v)) for u,v in zip(row,row[1:])]
    assert C[5] == (1,26,43) and all(min(z)>0 for z in C)
    A,B,E = [sum((p.mul_ground(z[i]) for p,z in zip(basis,C)),
                 sp.Poly(0,m,domain=sp.QQ)) for i in range(3)]
    for n in range(7):
        abc = tuple(P.eval(n) for P in (A,B,E))
        assert abc == (grid[n] if n < 6 else gamma(q,n))
        assert expanded(*abc) == mobius_chow(q,n)
    D = B*B - 4*A*E
    isolators = D.intervals(eps=sp.Rational(1,16))
    print("q =", q, "Newton triples =", C)
    print("D: degree, leading coefficient, constant =", D.degree(), D.LC(), D.eval(0))
    print("D ordinary-power coefficient signs =", [int(sp.sign(v)) for v in D.all_coeffs()])
    print("All real D-root isolators with multiplicities =", isolators)
    tests = {0}
    for (l,r),mult in isolators:
        tests.update(n for n in range(int(sp.floor(l)), int(sp.floor(r))+2) if n >= 0)
    for n in sorted(tests):
        if D.eval(n) < 0:
            abc = tuple(P.eval(n) for P in (A,B,E))
            H = mobius_chow(q,n)
            assert H == expanded(*abc)
            print("HIT: q,m,a,b,c,D,H ascending =", q,n,*abc,D.eval(n),H)
    assert (B-4*E).eval(0)>0 and (A-2*B+4*E).eval(0)>0
    print("Nonnegative m-root isolators of G_m(-1) =",
          (A-B+E).intervals(inf=0,eps=sp.Rational(1,32)), flush=True)
```
