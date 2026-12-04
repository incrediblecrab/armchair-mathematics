```python
from fractions import Fraction as Q
from math import factorial

# Real intervals have integer endpoints in units of 2^-80.
S = 2**80
def I(a, b=None):
    if b is None: b = a
    return (Q(a)*S // 1, -((-Q(b)*S) // 1))
def add(x,y): return (x[0]+y[0], x[1]+y[1])
def neg(x): return (-x[1],-x[0])
def mul(x,y):
    p = [a*b for a in x for b in y]
    return (min(p)//S, -((-max(p))//S))
def plus(z,w): return (add(z[0],w[0]),add(z[1],w[1]))
def minus(z,w): return plus(z,(neg(w[0]),neg(w[1])))
def times(z,w):
    a,b = z; c,d = w
    return (add(mul(a,c),neg(mul(b,d))),add(mul(a,d),mul(b,c)))
def scale(z,h): return (mul(z[0],h),mul(z[1],h))
def C(a): return (I(a),I(0))
def recip(z):
    a,b = z
    lo,hi = add(mul(a,a),mul(b,b))
    assert lo > 0
    return scale((a,neg(b)),(S*S//hi,-((-S*S)//lo)))
def widen(z,h): return plus(z,(h,h))

# log(x) = 2 atanh((x-1)/(x+1)); bound the omitted tail geometrically.
def log12(x):
    assert 1 <= x <= 2
    u = (x-1)/(x+1)
    m = 30
    v = 2*sum(u**(2*j+1)/(2*j+1) for j in range(m))
    return I(v, v+2*u**(2*m+1)/((2*m+1)*(1-u*u)))
L = {}
for n in range(1,33):
    k = n.bit_length()-1
    L[n] = add(mul(I(k),log12(Q(2))),log12(Q(n,2**k)))
    assert L[n][1] < 4*S

r = Q(1,10000)
c = (I(Q(1,2)),I(Q(14134725,1000000)))
assert Q(1,2)**2 + Q(14134725,1000000)**2 < 15**2
assert Q(2,2**33*factorial(33)) < Q(1,S)

# Compute exp(-c log(n)/128) through degree 32, then square seven times.
# The argument has modulus < 15*4/128 < 1/2. Each coordinate of the
# Taylor remainder has absolute value < 2*(1/2)^33/33! < one grid unit.
power = {}
for n in range(1,33):
    w = scale(c,mul(L[n],I(Q(-1,128))))
    term = acc = C(1)
    for j in range(1,33):
        term = scale(times(term,w),I(Q(1,j)))
        acc = plus(acc,term)
    acc = widen(acc,(-1,1))
    for j in range(7): acc = times(acc,acc)
    power[n] = acc

# Finite EM expression A(s) = sum_{n<32} n^-s + 32^-s H(s).
# The rising factorial and its derivative are propagated together.
def jet(z,P):
    v = recip(minus(z,C(1)))
    H = plus(scale(v,I(32)),C(Q(1,2)))
    dH = scale(times(v,v),I(-32))
    coeff = {0:Q(1,12*32), 2:Q(-1,720*32**3), 4:Q(1,30240*32**5)}
    p,dp = C(1),C(0)
    for j in range(5):
        t = plus(z,C(j))
        dp,p = plus(times(dp,t),p),times(p,t)
        if j in coeff:
            H = plus(H,scale(p,I(coeff[j])))
            dH = plus(dH,scale(dp,I(coeff[j])))
    a = times(P[32],H)
    da = times(P[32],minus(dH,scale(H,L[32])))
    for n in range(1,32):
        a = plus(a,P[n])
        da = minus(da,scale(P[n],L[n]))
    return a,da

A,_ = jet(c,power)
# |n^-z - n^-c| <= n^(-1/2)*(exp(r log n)-1) <= 1/2499,
# by exp(u) <= 1/(1-u) for 0 <= u <= 1/2500.
PD = {n:widen(z,I(Q(-1,2499),Q(1,2499))) for n,z in power.items()}
_,dA = jet(widen(c,I(-r,r)),PD)
d = minus(dA,C(Q(4,5)))

def grid(z,den):
    return [(lo*den//S,-((-hi*den)//S)) for lo,hi in z]
def l1(z):
    return Q(sum(max(-lo,hi) for lo,hi in z),S)

# On the 1/8-disk each |s+j|, j=0,...,5, is <16 and Re(s)>0.
assert Q(11,2)**2 + Q(14134725,1000000)**2 < (16-Q(1,8))**2
R = Q(16**6,42*factorial(6)*5*32**5)
assert R == Q(1,302400)
assert l1(A) + R < Q(1,25000)
assert l1(d) + R/(Q(1,8)-r) < Q(2,5)
print("A(c) coordinate intervals, units 1e-8:",grid(A,10**8))
print("A'(D)-4/5 coordinate intervals, units 1e-3:",grid(d,1000))
print("Both rational bounds passed, including EM and Cauchy errors.")
```
