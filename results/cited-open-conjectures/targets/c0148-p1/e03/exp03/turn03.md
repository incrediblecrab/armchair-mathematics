```python
import sympy as s
from itertools import accumulate
from math import comb

q,t,z,u,v = s.symbols("q t z u v", nonzero=True)
# h=N-3; encode t**h as an independent z, so the checks are uniform.
# theta=(2,2,1^(h-2)); e1 P_theta has just three Macdonald terms:
# mu=(3,2,1^(h-2)), eta=(2,2,2,1^(h-3)), and lambda=(2,2,1^(h-1)).
# The coefficients are 1, E, L by the single-box Macdonald Pieri rule.
E = (1-t**3)*(1-q)/((1-q*t**2)*(1-t))
L = ((1-q*t*z)*(1-q**2*z/t**2)/((1-q**2*z)*(1-q*z/t))
     * (1-z/t)*(1-q)/((1-q*z/t**2)*(1-t)))
# In (5.1), A_(ell-1)/A_ell = (q-1)(1-t^(s+2))/((1-t)(1-q*t^(s+1))),
# where s is the number of singleton rows. Ordinary Pieri then gives
# [s_lambda]e1 P_theta=2+X, [s_lambda]P_eta=1+Y, [s_lambda]P_lambda=1.
X = (q-1)*(1-z)/((1-t)*(1-q*z/t))
Y = (q-1)*(1-z/t)/((1-t)*(1-q*z/t**2))
# (1.1) hook product, omitting (t;t)_(h-2)*(1-t)^2.
H = (1-q**2*z)*(1-q*z/t)*(1-q*t**2)
from_pieri = H*(2+X-E*(1+Y)-L)

# Compact numerator suggested by the exact factorizations.
S = (t**2-z)/(1-t)  # sum(t^j, 2<=j<=h-1)
c0 = 1-S
c1 = 1+2*t+S-2*z/t-2*z
def rev(f):
    return z**2*f.xreplace({t:1/t,z:1/z})
B = c0 + q*c1 + q**2*rev(c1) + q**3*rev(c0)
assert s.cancel(from_pieri-(q-t)*B) == 0
print("Uniform numerator identity by Pieri and (1.1),(5.1): exact difference 0.")

# At q=1/u, t=u^d, z=u^(hd), exhibit u^3 B/(1-u)^2 as a positive sum.
# Each paired j contributes u^(jd+2) * [(2h-2j)d-2]_u.
# For the other four terms write I = starting monomial and C = middle
# monomial. L0/I is the opposite endpoint, with L0=u^(3+2hd).
# I*(1-C/I)*(1-L0/(C*I))/(1-u)^2 is a shifted product of q-integers.
L0 = u**3*z**2
pairs = [(u**2,u**2*z/t), (u**3,u**2*z/t),
         (u**2*t,u**2*z), (u**2*t,u**2*z)]
four = sum(I*(1-C/I)*(1-L0/(C*I)) for I,C in pairs)
js = (1-u)*(u**2*S-rev(S))
assert s.cancel(u**3*B.subs(q,1/u) - four - js) == 0
print("Uniform positive decomposition of specialized core: exact difference 0.")
print("Four (start, length1, length2) triples in the positive sum:")
print("(2,(h-1)d,(h+1)d-1); (3,(h-1)d-1,(h+1)d-2);",
      "twice (d+2,(h-1)d,(h-1)d-1).")

def exact_vector(h,d):
    L = 3+2*h*d
    a = [0]*(L+1)
    def add(i,w): a[i] += w
    for j in range(2,h):
        i,ell = j*d+2, (2*h-2*j)*d-2
        assert ell>=0
        for offset,sign in [(0,1),(1,-1),(ell,-1),(ell+1,1)]:
            add(i+offset,sign)
    for i,c in [(2,2+(h-1)*d),(3,2+(h-1)*d),
                (2+d,2+h*d),(2+d,2+h*d)]:
        assert c>=i and L-c>=i
        for offset,sign in [(i,1),(c,-1),(L-c,-1),(L-i,1)]:
            add(offset,sign)
    a = list(accumulate(accumulate(a)))
    assert a[-2:] == [0,0]
    a = a[:-2]
    # Multiply by [d]^2 [d+1] prod_{j=1}^{h-2} [jd].
    for k in [d,d,d+1]+[j*d for j in range(1,h-1)]:
        b = a+[0]*k
        for j,x in enumerate(a):
            b[j+k] -= x
        a = list(accumulate(b))[:-1]
    return a

for h,d in [(3,1),(4,2),(9,17),(15,53)]:
    a = exact_vector(h,d)
    assert a==a[::-1] and min(a)>=0
    print("N,d,first_nonzero,last_nonzero,sum =",h+3,d,
          next(i for i,x in enumerate(a) if x),
          max(i for i,x in enumerate(a) if x),sum(a))
    if (h,d)==(3,1): print("vector =",a)
```
