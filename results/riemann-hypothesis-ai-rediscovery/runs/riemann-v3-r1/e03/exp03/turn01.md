```python
from fractions import Fraction as Q
from math import factorial

# Real intervals have integer endpoints in units of 1/B.
B = 2**80
def floor(x): return x.numerator // x.denominator
def ceil(x): return -floor(-x)
def box(a, b=None):
    return floor(Q(a)*B), ceil(Q(a if b is None else b)*B)
def add(a,b): return a[0]+b[0], a[1]+b[1]
def neg(a): return -a[1], -a[0]
def mul(a,b):
    v = [x*y for x in a for y in b]
    return min(v)//B, -((-max(v))//B)
def pt(x,y=0): return box(x),box(y)
def plus(z,w): return add(z[0],w[0]),add(z[1],w[1])
def scale(z,a): return mul(z[0],box(a)),mul(z[1],box(a))
def times(z,w):
    x,y = z
    a,b = w
    return add(mul(x,a),neg(mul(y,b))), add(mul(x,b),mul(y,a))
def widen(z,e): return plus(z,(box(-e,e),box(-e,e)))

# log(u) = 2 atanh((u-1)/(u+1)), 1 <= u <= 2.
def log12(u):
    x = (u-1)/(u+1)
    assert 0 <= x <= Q(1,3)
    v = 2*sum(x**(2*j+1)/(2*j+1) for j in range(32))
    return box(v,v+2*x**65/(65*(1-x*x)))
def logn(n):
    k = n.bit_length()-1
    return add(mul(box(k),log12(Q(2))), log12(Q(n,2**k)))

t = Q(141347,10000)
def n_minus_s(n,x):
    L = logn(n)
    w = mul(box(-x/64),L),mul(box(-t/64),L)
    assert sum(max(map(abs,I)) for I in w) < B
    p = pt(1)
    for k in range(24,0,-1):
        p = plus(pt(1),scale(times(w,p),Q(1,k)))
    p = widen(p,Q(2,factorial(25)))  # tail for |w| <= 1
    for _ in range(6): p = times(p,p)
    return p

N = 16
bern = [Q(1,6),-Q(1,30),Q(1,42),-Q(1,30),Q(5,66),-Q(691,2730)]
q = Q(27,96)
# Uniform Euler-Maclaurin remainder and sum of correction-term bounds
# on |s-(1/2+it)| <= 1: |s+j| < 27 (0 <= j <= 11), Re s >= -1/2.
err = Q(1,100000)
assert Q(256,10)*q**12 < err
assert Q(256,27)*q**2/(1-q**2) < 1

def zeta_box(x):
    y = pt(0)
    for n in range(1,N): y = plus(y,n_minus_s(n,x))
    den = (x-1)**2+t*t
    A = pt(Q(1,2)+N*(x-1)/den,-N*t/den)
    rising = pt(1)
    for j in range(11):
        rising = times(rising,pt(x+j,t))
        if j%2 == 0:
            k = j//2+1
            A = plus(A,scale(rising,bern[k-1]/(factorial(2*k)*N**(2*k-1))))
    return widen(plus(y,times(n_minus_s(N,x),A)),err)

h = Q(1,32)
m,z,p = [zeta_box(Q(1,2)+d) for d in (-h,0,h)]
d1 = scale(plus(p,scale(m,-1)),1/(2*h))
d2 = scale(plus(plus(p,m),scale(z,-2)),1/h**2)
# Cauchy coefficient bounds |a_k| <= 70 on the unit disk control
# the discarded odd/even terms in the centered differences.
d1 = widen(d1,70*h*h/(1-h*h))
d2 = widen(d2,140*h*h/(1-h*h))
def millionths(z):
    return [(lo*10**6//B,-((-hi*10**6)//B)) for lo,hi in z]
for name,v in [('zeta(c)',z),("zeta'(c)",d1),("zeta''(c)",d2)]:
    print(name, 'Re, Im in millionths:', millionths(v))

def abs1(v): return sum(Q(max(map(abs,I)),B) for I in v)
r = Q(1,100)
sup2 = abs1(d2) + 70*(2/(1-r)**3-2)
print('upper bound for disk |zeta"|, rounded up in thousandths:',ceil(1000*sup2))
assert abs1(z) < Q(1,1000) and Q(d1[0][0],B) > Q(1,2) and sup2 < 20
```
