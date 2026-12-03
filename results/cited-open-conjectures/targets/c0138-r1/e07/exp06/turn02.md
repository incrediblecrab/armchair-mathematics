```python
from fractions import Fraction
from math import gcd
from sympy import integer_nthroot

# Independently reconstruct the four bin maxima from (r,t,A,w) alone.
rows = [
    (3000,    448821,    320246,   9, 571,    192777471,                4),
    (100000,  15657426,  11200665, 3, 3271,   55411596753319,          -1),
    (300000,  31855728,  22766023, 1, 144271, 672926482296102302889,   -1),
    (1000000, 111255290, 79460993, 1, 326951, 243592991946233538911435, 1),
]
scores = []
for upper, integral, primitive, r, t, A, w in rows:
    q, D = r*t, t**5
    p = A*r**5 + w
    k, rem = divmod(p**5 - w**5, q**5)
    assert rem == 0 and k >= 2 and not integer_nthroot(k, 5)[1]
    assert gcd(p, k*q) == gcd(A, w) == 1
    z = p*pow(w, -1, D) % D
    assert z % t != 1 and pow(z, 5, D) == 1
    B = r**5*pow(z-1, -1, D) % D
    j, rem = divmod(B*A-w, D)
    assert rem == 0 and gcd(j, A) == 1 and 2*A*abs(w) < D
    # The difference-of-fifths identity bounds the surd approximation
    # error by |w|^5/(q*p^4); Legendre then certifies convergence.
    assert 2*q*abs(w)**5 < p**4
    M, P = min(p**5, k*q**5), abs(w)**5*p*k*q
    R = Fraction(M**2, P**3)
    scores.append(R)
    n = 0
    while R*10**(n+1) < 1:
        n += 1
    assert Fraction(1, 10**(n+1)) <= R < Fraction(1, 10**n)
    print("bin_end", upper, "10^-%d <= R < 10^-%d" % (n+1,n))
    if upper <= 100000:
        print("r,t,z,j,A,w,p,q,k =", (r,t,z,j,A,w,p,q,k))
        print("R =", R)
assert all(x > y for x,y in zip(scores, scores[1:]))
for label, subset in [("all", rows), ("t>3000", rows[1:])]:
    print(label, "integral, primitive =", tuple(sum(row[i] for row in subset) for i in (1,2)))
```
