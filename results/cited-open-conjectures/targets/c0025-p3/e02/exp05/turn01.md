```python
from fractions import Fraction as Fr
from functools import cache
from math import prod

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return 0
    return prod(2**(n-i)-1 for i in range(k)) // prod(2**i-1 for i in range(1, k+1))

@cache
def gl(n):
    return prod(2**n-2**i for i in range(n))

@cache
def sp(a):
    return 2**(a*a) * prod(4**i-1 for i in range(1, a+1))

def orth(a, sign):
    return sp(a) // (2**(a-1)*(2**a+sign)) if a else 1

@cache
def polar_spaces(a, b, sign):
    # sign=0: polar-isotropic; otherwise: totally singular in the indicated form.
    factors = []
    for h in range(a-b+1, a+1):
        factors.append(4**h-1 if not sign else (2**h-sign)*(2**(h-1)+sign))
    return prod(factors) // prod(2**i-1 for i in range(1, b+1))

@cache
def contribution(a, s, sign):
    # Polar rank 2a, radical dimension s. sign=0 means Q is nonzero on the radical.
    nonzero = int(sign == 0)
    z = s-nonzero
    d = 2*a+s
    if nonzero:
        aut = sp(a) * (gl(s)//(2**s-1)) * 2**(2*a*z)
    else:
        aut = orth(a, sign) * gl(s) * 2**(2*a*s)
    numerator = 0
    for l in range(z+1):  # intersection dimension with the radical
        for b in range(a+1):  # dimension projected onto the symplectic quotient
            j = l+b
            count = gaussian(z,l) * polar_spaces(a,b,sign) * 2**(b*(z-l))
            r = d-j
            numerator += count * (-1)**r * 2**(r*(r-1)//2 + d-j)
    return Fr(numerator, 2**d * aut)

def delta(m, target):
    ambient = -target
    result = Fr()
    for a in range(m+1):
        k = m-a
        for sign in ((1,-1) if a else (1,)):
            witt = k-int(ambient != sign)
            for s in range(witt+1):
                result += contribution(a,s,sign)
        for s in range(1,k+1):
            result += contribution(a,s,0)
    return result

threshold = Fr(89,325)
rows = {}
for m in range(3,25):
    for eps in (1,-1):
        x = rows[m,eps] = delta(m,eps)
        assert (x*sp(m)).denominator == 1
        if m <= 6:
            print(m, '+' if eps==1 else '-', 'degree', 2**(m-1)*(2**m+eps),
                  'delta', x, 'margin', x-threshold, 'D', x*sp(m))
assert rows[3,-1] == Fr(4321,13440)
for eps in (1,-1):
    best = min(range(3,25), key=lambda m: rows[m,eps])
    print("sign",eps,"minimum rank",best,"delta",rows[best,eps],
          "margin",rows[best,eps]-threshold)
    print("ranks 3..10:", [round(float(rows[m,eps]),10) for m in range(3,11)])
    print("rank 24:",round(float(rows[24,eps]),14))

# All-rank certificate for m>=6. Conditional on either Dickson parity,
# E[N_j(F)*|F|^t] = 2^(jt)*mom(t)/|GL_j| whenever m>j+t.
# N_j counts totally singular j-spaces in F.
def mom(t):
    return sum(gaussian(t,i)*2**(i*(i+1)//2) for i in range(t+1))

# Cubic equal to 1 at 1, zero at 4,16,64, and negative above 64.
coeff = (4096,-1344,84,-1)
pmean = Fr(sum(c*mom(t) for t,c in enumerate(coeff)), 3*15*63)
lower = pmean * sum(Fr(1,2**j*gl(j)) for j in range(3)) / 2
print("moments",list(map(mom,range(4))),"cubic mean",pmean,
      "uniform lower",lower,"margin",lower-threshold)
assert all(x >= lower for (m,eps), x in rows.items() if m >= 6)
print("lower minus rank-3 minus:",lower-rows[3,-1])
```
