```python
from fractions import Fraction as F
from collections import Counter
from math import gcd
import sympy as sp

def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for tail in partitions(n-k, k):
            yield (k,) + tail

def direct(q, n):
    # Compute B and L directly from centralizer orders, then track the
    # determinant in the cyclic group algebra rather than by characters.
    m = q + 1
    B, L = [F(0)]*(n+1), [F(0)]*(n+1)
    for k in range(n+1):
        for lam in partitions(k, k):
            cols = [sum(x >= j for x in lam) for j in range(1, max(lam, default=0)+1)]
            c = F(q**sum(h*h for h in cols))
            for mult in Counter(lam).values():
                for j in range(1, mult+1):
                    c *= 1 - F((-1)**j, q**j)
            assert c.denominator == 1
            L[k] += 1/c
            if 1 not in lam:
                B[k] += 1/c
    R = []
    for k in range(n+1):
        R.append(B[k] - sum(L[i]*R[k-i] for i in range(1, k+1)))
    H = [[F(0)]*m for _ in range(n+1)]
    H[0][0] = 1
    for a in range(m):
        J = [[F(0)]*m for _ in range(n+1)]
        for k, row in enumerate(H):
            for e, v in enumerate(row):
                if v:
                    for j in range(n-k+1):
                        J[k+j][(e+a*j) % m] += v*R[j]
        H = J
    # The unrestricted determinant distribution is uniform in each
    # positive dimension and concentrated at the identity in dimension 0.
    return m*H[n][0] + sum(sum(row) for row in H[:n])

for q,n,want in [(7,4,F(24900091,60505200)), (2,9,F(6794450988656011,15388284309995520)),
                 (31,3,F(298841,894691)), (5,5,F(8317032389,20514375000))]:
    v = direct(q,n)
    print("partition / determinant-residue check", (q,n), v, v == want)
    assert v == want

# Derive delta_3(q) symbolically.  B through degree 3 has only the
# empty, (2), and (3) partitions; L_j is the total unipotent mass.
q = sp.symbols("q", positive=True)
m = q+1
L = [q**(j*(j-1)//2)/sp.prod(q**i-(-1)**i for i in range(1,j+1)) for j in range(4)]
B = [1,0,1/(q*m),1/(q**2*m)]
R = []
for k in range(4):
    R.append(sp.cancel(B[k]-sum(L[j]*R[k-j] for j in range(1,k+1))))
x = m*R[1]
y = m*(R[2]-R[1]**2/2)
w = m*(R[3]-R[1]*R[2]+R[1]**3/3)
for g in (1,3):
    su3 = 1+x+y+x**2/2+g*w+x*y+x**3/6
    want = (1-g/(q**2-q+1))/3+g/q**2
    assert sp.cancel(su3-want) == 0
    print("gcd(3,q+1)", g, "delta_3 - 1/3 =", sp.factor(want-sp.Rational(1,3)))

# For larger fields use the subtotal with NO norm-one eigenvalues.
# Relative to exp(-z)/(1-z), summing log-coefficient errors over
# character orders costs at most A = q/(q-1)^2; each individual
# omitted log series has l1 norm <= A/2. Exponentiating gives E below.
A = q/(q-1)**2
E = sp.factor(A/(1-A/2))
print("uniform error majorant E =", E, "; 1/E - (q-3) =", sp.factor(1/E-(q-3)))
assert sp.simplify(1/E-(q-3)-(sp.Rational(1,2)+1/q)) == 0
d = sp.Rational(11,30)  # minimum symmetric derangement proportion over n=2 or n>=4
print("q>=33, n!=3: lower bound", d - E.subs(q,33),
      "excess over 1/3", sp.factor(d - E.subs(q,33) - sp.Rational(1,3)))
```
