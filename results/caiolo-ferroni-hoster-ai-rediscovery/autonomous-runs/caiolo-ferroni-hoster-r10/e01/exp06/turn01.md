```python
from functools import cache
from math import comb
import sympy as s

q = s.symbols("q")
P = lambda f: s.Poly(f, q, domain=s.ZZ)
zero, one, Q = P(0), P(1), P(q)

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1) + Q**k * gaussian(n-1, k)

# (0,i,i) denotes I_i; (1,b,h) denotes A_(b,h).
types = [(0,i,i) for i in range(4)] + [
    (1,b,h) for b in range(7) for h in range(max(0,b-3), min(3,b)+1)
]
types.sort(key=lambda t: (t[0]+t[1], t))
r = [t[0]+t[1] for t in types]
n = len(types)
assert n == 20 and r[0] == 0 and r[-1] == 7

def count(lower, upper):
    u,a,i = lower
    v,b,h = upper
    if not u:
        return gaussian(h,i)
    if not v or not (i <= h and 0 <= a-i <= b-h):
        return zero
    return Q**(b-a+(h-i)*(a-i)) * gaussian(h,i) * gaussian(b-h,a-i)

# Each entry sums over lower flats of one type in a fixed upper flat.
# This convention sends incidence convolution to matrix multiplication.
Z = [[count(u,v) for v in types] for u in types]
M = [[zero for _ in types] for _ in types]
for i in range(n):
    assert Z[i][i] == one and all(z.is_zero for z in Z[i][:i])
    M[i][i] = one
    for j in range(i+1,n):
        M[i][j] = -sum((M[i][k]*Z[k][j] for k in range(i,j)), zero)

# Compute the bottom row of -bar(K)^(-1), K=(chi^rev)^sgn.
H = [[one]]
for j in range(1,n):
    row = [zero]*r[j]
    for i in range(j):
        d = r[j]-r[i]
        if not d or Z[i][j].is_zero:
            continue
        K = [zero]*(d+1)
        for k in range(i,j+1):
            K[r[k]-r[i]] += (-1)**d * M[i][k]*Z[k][j]
        assert sum(K, zero).is_zero
        tail = zero
        for e in range(d-1,-1,-1):
            tail += K[e+1]  # [x^e] K/(x-1)
            for a,ha in enumerate(H[i]):
                row[a+e] += ha*tail
    H.append(row)

h = H[-1]
g = []
for k in range(4):
    g.append(h[k] - sum((g[j]*comb(6-2*j,k-j) for j in range(k)), zero))
for k in range(7):
    assert h[k] == sum((g[j]*comb(6-2*j,k-j)
                        for j in range(min(k,3)+1)), zero)

# H(x) = x^3 R((1+x)^2/x), R(y)=a*y^3+b*y^2+c*y+d.
a,b,c,d = g
delta = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
print("R coefficients, descending in y:")
for p in g:
    print(s.factor(p.as_expr()))
print("H at q=2, ascending in x:", [p.eval(2) for p in h])
print("R at q=2, descending in y:", [p.eval(2) for p in g])
print("disc degree, leading coefficient, value at 2:",
      delta.degree(), delta.LC(), delta.eval(2))
print("disc factors (ascending q coefficients, multiplicity):",
      delta.content(), [(list(reversed(f.all_coeffs())), m)
                        for f,m in delta.factor_list()[1]])
print("isolating intervals of all real disc zeros (with multiplicity):",
      delta.intervals(eps=s.Rational(1,1000)))
print("minimum coefficient after q -> q+2, for a,b,c,d,disc:",
      [min(p.shift(2).all_coeffs()) for p in [*g,delta]])
```
