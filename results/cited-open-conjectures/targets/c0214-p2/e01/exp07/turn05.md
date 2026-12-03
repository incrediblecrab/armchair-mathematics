```python
from math import comb, factorial, prod
from fractions import Fraction

def H(k, t):
    return int(k == 0) if t == 0 else comb(t+k-1, k)

def rising(x, k):
    return prod(range(x, x+k))

def scaled_power(vals, start):
    # d! times the ordinary-power coefficients at nodes start,...,start+d.
    dif = []
    while vals:
        dif.append(vals[0])
        vals = [v-u for u,v in zip(vals, vals[1:])]
    p, scale = [dif[-1]], 1
    for j in range(len(dif)-2, -1, -1):
        scale *= j+1
        e = start+j
        p = [scale*dif[j]-e*p[0], *(u-e*v for u,v in zip(p,p[1:])), p[-1]]
    return p

def ev(p, x):
    s = 0
    for c in reversed(p):
        s = s*x+c
    return s

# Q_a(t)=Omega/stair. After multiplication by 2*(2r)^{rising a},
# the beta-binomial expression has degree <=a in each of r and t:
# its jth scaled beta moment is (r)^{rising j}(2r+j)^{rising(a-j)}.
def row(r, a):
    M = [rising(r,j)*rising(2*r+j,a-j) for j in range(a+1)]
    vals = []
    for t in range(1,a+3):
        n = t-1
        def term(k):
            return sum((-1)**j*comb(n,j)*M[j]*H(k-j,n)
                       for j in range(min(n,k)+1))
        vals.append(2*M[0]*H(a,t)-2*term(a)-(t+1)*term(a-1))
    v = scaled_power(vals[:-1],1)
    assert ev(v,a+2) == factorial(a)*vals[-1]
    q0 = Fraction(v[0], 2*M[0]*factorial(a))
    stair_linear = prod(Fraction(j-1,2*j-1) for j in range(2,r+1))
    predicted = Fraction(2**(r-2)*factorial(r)*(3*a+4*r-5)*factorial(a+r-3),
                         factorial(a+2*r-1))
    assert q0*stair_linear == predicted
    return v

certified, inconclusive, entries = [], [], 0
for a in range(3,41):
    grid = [row(r,a) for r in range(3,a+5)]
    # Exactly reconstruct (a!)^2 * 2*(2r)^{rising a}*Q_a in t and h=r-3.
    mat = []
    for col in zip(*grid):
        p = scaled_power(col[:-1],0)
        assert ev(p,a+1) == factorial(a)*col[-1]
        mat.append(p)
    if all(min(p) >= 0 for p in mat):
        certified.append(a)
    else:
        inconclusive.append(a)  # a sign here is not a counterexample
    entries += (a+1)**2
    if a == 3:
        print("a=3 numerator matrix: rows = t powers, columns = (r-3) powers:",mat)
print("All-r nonnegativity certificates for a =",certified)
print("Inconclusive a =",inconclusive,"; exact bivariate entries checked =",entries)
print("Verified linear coefficient 2^(r-2)*r!*(3a+4r-5)*(a+r-3)!/(a+2r-1)! on every interpolation grid.")
```
