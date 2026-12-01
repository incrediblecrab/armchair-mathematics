```python
from functools import cache
from math import comb, factorial
import sympy as sp

m = sp.symbols("m")

@cache
def gaussian(n, k, q):
    if not 0 <= k <= n:
        return 0
    if k == 0:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

def gamma(q, M):
    f = [0]*32
    def extend(mask, d, j, count):
        f[mask] += count
        for r in range(d+j+1, 6):
            for k in range(j, min(M, r-d)+1):
                e = r-k
                # Only a first old step from dimension 0 to 1 can select p.
                old = gaussian(6-d, e-d, q) - int(d == 0 and e == 1)
                new = comb(M-j, k-j)
                extend(mask | (1 << (r-1)), e, k, count*old*new)
    extend(0, 0, 0, 1)
    h = f.copy()
    for i in range(5):
        for mask in range(32):
            if mask & (1 << i):
                h[mask] -= h[mask ^ (1 << i)]
    return tuple(sum(h[31 ^ S] for S in range(16)
                     if not (S & (S << 1)) and S.bit_count() == k)
                 for k in range(3))

basis = [sp.prod(m-i for i in range(j))/factorial(j) for j in range(6)]
for q in (11, 31, 127):
    row = [gamma(q, M) for M in range(6)]
    C = []
    while row:
        C.append(row[0])
        row = [tuple(y-x for x,y in zip(u,v)) for u,v in zip(row, row[1:])]
    print("\nq =", q, "Newton coefficients (a,b,c), in increasing order:", C)
    assert C[5] == (1,26,43)
    A,B,E = [sp.Poly(sum(z[i]*p for z,p in zip(C,basis)), m, domain=sp.QQ)
             for i in range(3)]
    assert tuple(P.eval(6) for P in (A,B,E)) == gamma(q,6)
    D = B*B - 4*A*E
    intervals = D.intervals(eps=sp.Rational(1,16))
    print("D: degree, leading coefficient, D(0):", D.degree(), D.LC(), D.eval(0))
    print("D coefficient signs (descending):", [int(sp.sign(c)) for c in D.all_coeffs()])
    print("All real D-root isolators with multiplicity:", intervals)
    bounds = [I for I,_ in intervals]
    samples = ([bounds[0][0]-1] +
               [(u[1]+v[0])/2 for u,v in zip(bounds,bounds[1:])] +
               [bounds[-1][1]+1]) if bounds else [0]
    print("D signs on successive open gaps:", [int(sp.sign(D.eval(t))) for t in samples])
    # A negative component meeting N contains 0 or the first integer after its left root.
    tests = {0}
    for l,r in bounds:
        tests.update(n for n in range(int(sp.floor(l)), int(sp.floor(r))+2) if n >= 0)
    hits = [n for n in sorted(tests) if D.eval(n)<0]
    print("Integer boundary tests:", sorted(tests), "negative witnesses:", hits)
    for n in hits:
        print("HIT q,m,a,b,c,D:", q,n,*(P.eval(n) for P in (A,B,E,D)))
```
