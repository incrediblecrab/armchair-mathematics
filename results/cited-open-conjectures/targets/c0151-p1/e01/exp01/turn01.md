```python
from itertools import product, combinations
import sympy as S

x = S.symbols("x")
eps = S.Rational(1, 1024)

def symmetric(r, a, b, c):
    return [
        (S.Poly((x-(r-1)*a)*(x*x-r*b*c)-(r-1)**2*a*b*x, x), 1),
        (S.Poly(x*x+a*x-a*b, x), r-1),
    ]

def exceptional(r, a, b, A, B, c):
    k = r-1
    Q = S.Matrix([
        [0, k*a,     0, k*b,     0],
        [A, (k-1)*a, B, (k-1)*b, 0],
        [0, k*a,     0, 0,       c],
        [A, (k-1)*a, 0, 0,       c],
        [0, 0,       B, k*b,     0],
    ])
    return [(Q.charpoly(x).as_poly(), 1), (S.Poly(x*x+a*x-a*b, x), r-2)]

def free(pairs, c):
    w = [a for a,b in pairs] + [b for a,b in pairs] + [c]
    def adjacent(i,j):
        i,j = sorted((i,j))
        return (i < j < 3 or
                (i < 3 <= j < 6 and j != i+3) or
                (3 <= i < 6 and j == 6))
    Q = S.Matrix(7, 7, lambda i,j: w[j] if adjacent(i,j) else 0)
    return [(Q.charpoly(x).as_poly(), 1)]

def search(stage, cases):
    total = discarded = 0
    best = None
    for r, params, n, d, c, make_polys in cases:
        total += 1
        if 2*r*r*d <= (r-1)**2*(2*n-c):
            discarded += 1
            continue
        polys = make_polys()
        lo = hi = 0
        for p, copies in polys:
            for (a,b), mult in p.intervals(eps=eps, inf=0):
                lo += copies*mult*max(a,0)**2
                hi += copies*mult*b*b
        target = (r-1)**2*n*n
        if r*r*hi >= target:
            print("RECHECK", stage, r, params, n, polys, "s+ in", (lo,hi))
            if r*r*lo > target:
                raise SystemExit("Certified counterexample")
        upper_ratio = r*r*hi/target
        if best is None or upper_ratio > best[0]:
            best = (upper_ratio, r, params, n, lo, hi)
    print(stage, "total / Z-discarded / root-isolated:",
          total, discarded, total-discarded)
    print("Largest upper endpoint for r²s+/((r-1)²n²), among survivors:", best)

def symmetric_cases():
    for r in range(3,7):
        for a,b,c in product(range(1,7), repeat=3):
            yield r,(a,b,c),r*(a+b)+c,r*b,c,lambda: symmetric(r,a,b,c)

def exceptional_cases():
    for r in range(3,7):
        for a,b,A,B,c in product(range(1,4), repeat=5):
            if (a,b) != (A,B):
                yield (r,(a,b,A,B,c),(r-1)*(a+b)+A+B+c,(r-1)*b+B,c,
                       lambda: exceptional(r,a,b,A,B,c))

def free_cases():
    # Simultaneous permutations of the three (X_i,Y_i) pairs are isomorphisms.
    # Repeated pairs were already covered by the first two stages.
    for pairs in combinations(product(range(1,4), repeat=2), 3):
        for c in range(1,4):
            yield (3,(pairs,c),sum(a+b for a,b in pairs)+c,
                   sum(b for a,b in pairs),c,lambda: free(pairs,c))

search("symmetric", symmetric_cases())
search("one exceptional pair", exceptional_cases())
search("seven free weights", free_cases())

# All-weights certificate. Deleting any one cell leaves an r-colorable graph H.
# Delete a smallest cell of weight t and degree D. By interlacing for s-
# and Ando-Lin on H, s+(G) <= q*2m(G) + 2*t*D/r, with q=(r-1)/r.
# To bound the Turán deficit F=q*n²-2m, subtract t from EVERY weight.
# The residual weights have total U and r-colorable support, so F(residual)>=0.
# The linear coefficient uses the maximum unweighted cell degree 2(r-1).
r,t,U,h = S.symbols("r t U h")
q = (r-1)/r
k = 2*r+1
base_2m = r*(r-1) + 2*r*(r-1) + 2*r
F_lower = 2*t*U*(q*k-2*(r-1)) + t*t*(q*k*k-base_2m)
# Use D <= n = U+k*t. This lower-bounds (r-1)^2*n²-r²*s+.
margin = S.Poly(S.cancel(r*r*q*F_lower-2*r*t*(U+k*t)), t,U)
print("All-weights margin lower bound:", margin.as_expr().collect(t))
for powers, coeff in margin.terms():
    shifted = S.Poly(coeff.subs(r,h+3), h)
    print("Coefficient of t^%d U^%d at r=h+3:" % powers, shifted.as_expr())
    assert all(v >= 0 for v in shifted.all_coeffs()) and shifted.eval(0) > 0
```
