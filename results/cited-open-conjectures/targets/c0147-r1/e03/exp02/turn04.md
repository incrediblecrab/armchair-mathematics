```python
from collections import Counter
from itertools import accumulate
from math import comb
import sympy as sp

# Dual Macdonald Cauchy kernel in two y variables at k=3. If f_s is
# [y1^(2r+s)y2^(r-s)] s_(r^3)[(y1+y2)(1+q+q^2)], complementing
# inside the rectangle and applying Schur Cauchy gives
# f_s = q^(r+2s) h_(r-s)(1,q,q,q^2,q^2,q^2,q^3,q^3,q^4).
# Extract the P_(2r,r) coefficient by triangular inversion. At k=3
# only s=0,1,2,3 survive. We also check the inverse row directly below.
q,z = sp.symbols("q z")
def P(f):
    return sp.Poly(f,z,q,domain=sp.ZZ)
one = P(1)
qs = [P(q**i) for i in range(32)]
Z = P(z)
L = [one-qs[i]*Z for i in range(7)]
elem = [one, P(q**2+q**3+q**4), P(q**5+q**6+q**7), qs[9]]
weights = [(4,5),(2,5),(1,4),(1,2)]
mult = (1,2,3,2,1)

# Remove q^r, [r+6], and the common positive dual-hook product.
# The resulting T_r is sum_s (-1)^s e_s(q^2,q^3,q^4)
#        * [r+a_s][r+b_s] * h_(r-s), with (a_s,b_s) as above.
# Compute the reduced generating function sum_r z^r T_r(q).
parts = []
for j in range(3):
    R = P(0)
    for s,(a,b) in enumerate(weights):
        v = (one, -(qs[a+s]+qs[b+s]), qs[a+b+2*s])[j]
        R += (-1)**s * elem[s]*Z**s*v
    den = Counter({j+i:v for i,v in enumerate(mult)})
    for i in list(den):
        while den[i]:
            quo,rem = divmod(R,L[i])
            if not rem.is_zero:
                break
            R = quo
            den[i] -= 1
    parts.append((R,den))
den = Counter()
for R,f in parts:
    den |= f
num = P(0)
for R,f in parts:
    for i,n in (den-f).items():
        R *= L[i]**n
    num += R
num = num.exquo((one-qs[1])**2)
for i in list(den):
    while den[i]:
        quo,rem = divmod(num,L[i])
        if not rem.is_zero:
            break
        num = quo
        den[i] -= 1
print("Reduced generating series: denominator multiplicities (i : power of 1-z*q^i)",dict(+den))
for i in range(num.degree(z)+1):
    row = sorted((j,int(c)) for (t,j),c in num.terms() if t==i)
    print("numerator z-degree",i,"q-degree:coefficient",row)
print("numerator signs",dict(Counter(1 if c>0 else -1 for m,c in num.terms())),flush=True)

# Exact independent check of the k=3 inverse row. P_(2r+j,r-j)
# is a determinant shift of the one-row P_(r+2j), given by Lemma 3.6.
from fractions import Fraction
def invcheck(r,Q):
    def qi(i): return (Q**i-1)//(Q-1)
    def g(i): return qi(i+1)*qi(i+2)//qi(2)
    ell = [Fraction((-1)**s * int(elem[s].eval(z,0).eval(q,Q)) *
                    qi(r+a)*qi(r+b), Q**(2*s)*qi(r+4)*qi(r+5))
           for s,(a,b) in enumerate(weights)]
    for j in range(r+1):
        v = sum(ell[s]*g(j-s)*g(r+j+s) for s in range(min(3,j)+1))/g(r+2*j)
        assert v == (j==0), (r,Q,j,v)
for r in (3,7,24,60):
    for Q in (2,3,7):
        invcheck(r,Q)

# Expand via the common denominator, using only additions of exact ints.
# All tested coefficients of the stronger core T_r, including its ends.
RMAX = 240
rows = [[0]*(6*r+8) for r in range(RMAX+1)]
for (r,d),v in num.terms():
    rows[r][d] += int(v)
for d,m in sorted(den.items()):
    for _ in range(m):
        for r in range(1,RMAX+1):
            a = rows[r]
            for i,v in enumerate(rows[r-1]):
                a[i+d] += v
neg = zeros = tested = 0
for r,a in enumerate(rows):
    assert a == a[::-1]
    if r < 3:
        continue
    tested += len(a)
    zeros += a.count(0)
    neg += sum(v<0 for v in a)
    if r in (3,16,60,120,240):
        print("r,deg,min,center,T(1):",r,len(a)-1,min(a),a[(len(a)-1)//2],sum(a))
    if min(a)<0:
        print("negative core only, NOT a Schur counterexample:",r,a.index(min(a)),min(a))
        break
print("stronger k=3 core: tested, zero, negative =",tested,zeros,neg,flush=True)
```
