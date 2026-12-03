```python
from fractions import Fraction
from itertools import combinations, product
from math import factorial, gcd

# Jets store derivatives at zero, so the cubic component is 6*[t^3].
one = (1, 0, 0, 0)

def mul(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return a*e, a*f+b*e, a*g+2*b*f+c*e, a*h+3*b*g+3*c*f+d*e

def linear(x, u, v):
    a,b,c,d = x
    return u*a, u*b+v*a, u*c+2*v*b, u*d+3*v*c

def moment(n):
    x = one
    for h in range(1,n+1):
        x = linear(x,n+1-h,h)
    return x

pairs = list(combinations(range(4),2))
left = {}
for i,j in pairs:
    u,v = sorted(set(range(4))-{i,j})
    a = mul(moment(u+8),moment(v+9))
    b = mul(moment(v+8),moment(u+9))
    left[i,j] = tuple((-1)**(i+j+5)*(x-y) for x,y in zip(a,b))

def cubic(C, D):
    out = 0
    for i,j in pairs:
        a,b = mul(C[i],D[j]),mul(C[j],D[i])
        out += mul(left[i,j],tuple(x-y for x,y in zip(a,b)))[3]
    return out

# For J=(8,9,N,N+8), divide each of the last two columns by N!.
# In f_{N+ell}, the first N reversed factors then have slopes
# (N+ell+1)/h-1 and constant 1, h=1,...,N. Substitute independent
# variables X,Y,Z for sum 1/h, sum 1/h^2, sum 1/h^3.
def col_entry(N, ell, X, Y, Z):
    A = N+ell+1
    s1 = A*X-N
    s2 = A*A*Y-2*A*X+N
    s3 = A**3*Z-3*A*A*Y+3*A*X-N
    v = (1,s1,s1*s1-s2,s1**3-3*s1*s2+2*s3)
    for h in range(1,ell+1):
        v = linear(v,N+h,ell+1-h)
    return v

def H(N,k):
    return sum(Fraction(1,h**k) for h in range(1,N+1))

def P(N,X,Y,Z):
    return cubic([col_entry(N,i,X,Y,Z) for i in range(4)],
                 [col_entry(N,8+i,X,Y,Z) for i in range(4)])

def direct(N):
    return cubic([moment(N+i) for i in range(4)],
                 [moment(N+8+i) for i in range(4)])

for N in (16,17,32,280):
    assert factorial(N)**2 * P(N,H(N,1),H(N,2),H(N,3)) == direct(N)

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return out

# P has degree <=16 in N (ell1+ell2+3 <= 8+3+2+3),
# degree <=3 in X, and is affine in (Y,Z) since their jet orders
# are 2 and 3. Use the four corners of [1,2]^2. Compute 6*P in
# the basis binom(N-N0,j)*(X-X0)^h; both factors are nonnegative
# for integral N>=N0 and real X>=X0.
for N0,X0 in ((16,3),(32,4),(96,5),(256,6),(1024,7)):
    assert H(N0,1) >= X0
    all_ok = True
    stats = []
    for Y,Z in product((1,2), repeat=2):
        rows = []
        for N in range(N0,N0+18):
            a,b,c,d,e = differences([P(N,X0+x,Y,Z) for x in range(5)])
            assert e == 0
            rows.append((6*a,6*b-3*c+2*d,3*c-3*d,d))
        coeff = [differences(list(col)) for col in zip(*rows)]
        assert all(col[-1] == 0 for col in coeff)
        v = [c for col in coeff for c in col[:17]]
        counts = tuple(sum(((c>0)-(c<0)) == s for c in v) for s in (-1,0,1))
        stats.append(((Y,Z),counts,min(c for c in v if c>0),rows[0][0]))
        all_ok &= min(v) >= 0 and rows[0][0] > 0
    print("base N0,X0:",N0,X0,"certified:",all_ok,
          "corner, (-,0,+), smallest positive coefficient, origin value:", stats,
          flush=True)
    if all_ok:
        finite = [direct(N) for N in range(16,N0,4)]
        print("remaining k>=0 below cutoff, nonpositive count:",
              len(finite),sum(c<=0 for c in finite))
        break
```
