```python
from fractions import Fraction as F
from math import gcd
import sympy as s

def leading(r, J):
    a = [F(1)]
    for j in range(1, J + 1):
        a.append(-a[-1]*(r-2*j+2)*(r-2*j+1)/(2*j*(2*r-2*j+1)))
    return a

def product_prefix(rows, J):
    b = [F(1)] + [F(0)]*J
    for r in rows:
        a = leading(r, J)
        b = [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(J+1)]
    return b

def mod(q, p):
    return int(q.numerator)*pow(int(q.denominator), -1, p) % p

b = product_prefix([F(-5,3), F(-2,3), F(1,3)], 5)
def minor(b, cols):
    return s.Matrix([[b[i+j] for j in cols] for i in range(3)]).det()

h = minor(b, [0,1,2])
h_alt = minor(b, [0,1,3])
print("H012, H013 =", h, h_alt)
print("numerator gcd =", gcd(int(h.p), int(h_alt.p)))
print("one-hole numerator factors =", s.factorint((b[2]-b[1]**2).numerator))
print("prefix denominator factors =", s.factorint(s.ilcm(*(t.denominator for t in b))))

p = 685301
assert s.isprime(p) and p % 6 == 5
k, n = (p-5)//6, (p-1)//2
I = (2*k,2*k+1,2*k+2)
actual = product_prefix(list(map(F,I)), 5)
bm = [mod(t,p) for t in actual]
assert bm == [mod(t,p) for t in b]
print("exceptional p, actual rows, b0..5, H012, H013 mod p =",
      p, I, bm, int(minor(bm,[0,1,2]))%p, int(minor(bm,[0,1,3]))%p)

# Write L in ordinary derivatives to check for a removable common factor,
# then compute the actual degree at infinity on the first two terms of R.
x = s.symbols('x')
a = [-72*(x*x-1)*(x*x-7)**2*(2*x*x+1),
     24*x*(x*x-1)*(x*x+11)*(2*x*x+13),
     -4*(x*x-1)*(2*x**4+233*x*x-28),
     -6*x*(x*x-1)*(8*x*x-29), -(4*x*x-1)*(x*x-7)]
D = 3*(1-x*x)
power = [s.Integer(1)]
coeff = [s.Integer(0)]*5
for i in range(5):
    for j,v in enumerate(power):
        coeff[j] += a[i]*v
    power = [s.expand(D*((s.diff(power[j],x) if j<len(power) else 0)
                         +(power[j-1] if j else 0))) for j in range(len(power)+1)]
common = s.monic(s.gcd_list(coeff), x)
print("ordinary differential coefficient gcd =", common)
red = [s.cancel(t/common).expand() for t in coeff]
print("reduced leading derivative coefficient =", s.factor(red[4]))
print("reduced shift =", max(s.degree(t,x)-j for j,t in enumerate(red)))
f = 1/x + s.Rational(b[1].numerator,b[1].denominator)/x**3
Lf = s.expand(sum(t*s.diff(f,x,j) for j,t in enumerate(red)))
print("reduced L(R), normalized leading terms at infinity: x^5, x^3 =",
      Lf.coeff(x,5), Lf.coeff(x,3))

# A full-row certificate at the prime where the first 3x3 test is silent.
# h_r=r! Q_r(c); stop failed candidates at the first zero. On success
# unscale the product and independently redo the unscaled recurrence.
def scaled(c):
    prev = cur = fact = prod_h = prod_fact = 1
    for r in range(1,n):
        prev,cur = cur, ((2*r+1)*(c if r&1 else 1)*cur-r*r*prev)%p
        if not cur:
            return 0
        fact = fact*(r+1)%p
        prod_fact = prod_fact*fact%p
        prod_h = prod_h*cur%p
    return prod_h*pow(prod_fact,-1,p)%p

for c in range(2,p):
    if pow(c,n,p) != p-1:
        continue
    prod = scaled(c)
    if prod:
        prev = cur = check = 1
        selected = []
        for r in range(1,n):
            prev,cur = cur, (((2*r+1)*(c if r&1 else 1)*cur-r*prev)*pow(r+1,-1,p))%p
            check = check*cur%p
            if r+1 in I:
                selected.append(cur)
        assert check == prod
        print("exceptional prime full witness: p,n,c,c^n,selected Q values,full product =",
              p,n,c,pow(c,n,p),selected,prod)
        break
else:
    raise ArithmeticError("no full survivor")
```
