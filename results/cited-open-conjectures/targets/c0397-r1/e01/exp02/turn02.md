```python
from fractions import Fraction
from itertools import combinations
from math import comb, gcd
import sys
import sympy as sp

sys.set_int_max_str_digits(0)
W, N = 13, 256
x = sp.Symbol("x")

# Independent reconstruction from the JS recurrence at negative integers:
# E[s][r] = [y^s v^r] product_{j=1}^m (y + j + j^2 v).
# For m=k+s, this equals (-1)^r p_{k,k-r}(-m-1).
E = [[int(s == r == 0) for r in range(4)] for s in range(W)]
values = {k: [0]*W for k in range(3, N+1)}
for m in range(1, N+W):
    E = [[m*E[s][r] + (m*m*E[s][r-1] if r else 0)
          + (E[s-1][r] if s else 0)
          for r in range(4)] for s in range(W)]
    for s in range(W):
        if m-s in values:
            values[m-s][s] = E[s][3]

def js_top(k):
    # Reverse the defining generating function using
    # sum_{m>=1} p(-m)y^m = -F(1/y), F(y)=sum_{n>=0} p(n)y^n.
    v = values[k]
    return tuple(sum((-1)**b * comb(2*k+4, b) * v[j-b]
                     for b in range(j+1)) for j in range(W))

def insert(a, d, L):
    return tuple((L-d+j)*a[j] + ((d+2-j)*a[j-1] if j else 0)
                 for j in range(W))

def scaled_hermite(a, d):
    g = gcd(*a)
    q = a[0] // g
    c = [1] + [(a[j]//g)*q**(j-1) for j in range(1, W)]
    t = [d]
    for j in range(1, W):
        t.append(-j*c[j] - sum(c[b]*t[j-b] for b in range(1, j)))
    return q, [[t[i+j] for j in range(7)] for i in range(7)]

def positive_definite(K):
    # Bareiss pivots are successive leading principal determinants.
    A = [r[:] for r in K]
    prev = 1
    for u in range(len(A)):
        p = A[u][u]
        if p <= 0:
            return False
        for i in range(u+1, len(A)):
            for j in range(i, len(A)):
                z = (p*A[i][j] - A[i][u]*A[u][j]) // prev
                A[i][j] = A[j][i] = z
        prev = p
    return True

zero = (0,)*W
row = [(1,) + zero[1:], (1, 1) + zero[2:], zero, zero]
pd = psd_singular = simple_derivatives = tested = 0
for k in range(2, N+1):
    new = [zero]*4
    for r in range(min(k, 3)+1):
        d, L = k+r-2, 2*k+r-2
        a = row[r]
        if r:
            a = tuple(u+v for u, v in zip(a, insert(row[r-1], d-1, L-1)))
        new[r] = insert(a, d, L)
    row = new
    if k < 3:
        continue
    a = js_top(k)
    assert a == row[3], ("JS vs insertion mismatch", k)
    if k < 25:
        continue
    d = k+2
    q, K = scaled_hermite(a, d)
    if positive_definite(K):
        pd += 1
    else:
        M = sp.Matrix(K)
        for size in range(1, 8):
            for J in combinations(range(7), size):
                v = int(M.extract(J, J).det(method="bareiss"))
                if v < 0:
                    print("Negative full Hermite minor: k, i, global indices =", k, k-3, J)
                    print("Exact determinant =", Fraction(v, q**(2*sum(J))))
                    print("Top 13 descending =", a)
                    sys.exit()
        psd_singular += 1

    # Q = P^(d-12)/(d-12)!; exact rational real-root isolation with multiplicities.
    Q = sp.Poly.from_list([a[j]*comb(d-j, 12-j) for j in range(W)], x,
                          domain=sp.ZZ).primitive()[1]
    roots = Q.intervals()
    real = sum(mult for _, mult in roots)
    if real < 12:
        print("Nonreal derivative witness: k, i, d, derivative order =", k, k-3, d, d-12)
        print("Primitive derivative descending =", Q.all_coeffs())
        print("All real isolating intervals with multiplicities =", roots)
        print("Number of nonreal derivative zeros =", 12-real)
        sys.exit()
    assert all(hi <= 0 for (lo, hi), mult in roots) and Q.TC() > 0
    simple_derivatives += int(len(roots) == 12)
    tested += 1

print("Independent JS and insertion top-13 arrays agree for every k from 3 to", N)
print("k=25..256: tested, full 7x7 positive definite, PSD singular =", tested, pd, psd_singular)
print("Degree-12 derivatives with 12 distinct negative zeros =", simple_derivatives)
```
