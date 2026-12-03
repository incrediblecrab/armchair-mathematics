```python
from fractions import Fraction as F
from math import comb, factorial
from sympy import bernoulli

# Enclose [w^n] D(2+3w/(1-w)), n=1,...,128, without assuming RH.
K, N, J = 128, 128, 64
T, B = K+1, 1 << 640
O = (0, 0)
def ceildiv(a,b): return -((-a)//b)
def box(x):
    x = F(x)*B
    return (x.numerator//x.denominator, ceildiv(x.numerator,x.denominator))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[1],-x[0])
def times(x,n): return (x[0]*n,x[1]*n) if n>=0 else neg(times(x,-n))
def byint(x,n): return (x[0]//n,ceildiv(x[1],n))
def mul(x,y):
    p = [a*b for a in x for b in y]
    return (min(p)//B,ceildiv(max(p),B))
def quo(x,y):
    assert y[0]>0
    return mul(x,(B*B//y[1],ceildiv(B*B,y[0])))
def widen(x,e): return (x[0]-e,x[1]+e)
def reduced_log(a,b):
    assert b<=a<=2*b
    v = box(F(a-b,a+b))
    v2, h = mul(v,v), O
    for j in range(220):
        h = add(h,byint(times(v,2),2*j+1))
        v = mul(v,v2)
    assert 18*B < 8*441*3**441
    return (h[0],h[1]+1)
log2 = reduced_log(2,1)
def logint(n):
    k = n.bit_length()-1
    return add(times(log2,k),reduced_log(n,1<<k))
def power_jet(n):
    # Taylor coefficients of n^(-2-t).
    a, v = [box(F(1,n*n))], neg(logint(n))
    for k in range(1,T+1):
        a.append(byint(mul(a[-1],v),k))
    return a
def bernfac(j):
    b = bernoulli(2*j)
    return F(int(b.p),int(b.q)*factorial(2*j))
bf = [None]+[bernfac(j) for j in range(1,J+1)]

# Euler–Maclaurin at N, through the term B_(2J). Put s=2+t.
# After factoring out N^(-s), the tail approximant is
# N/(1+t) + 1/2 + sum_j bf[j]*(s)_(2j-1)/N^(2j-1).
q = [box(N*(-1)**k) for k in range(T+1)]
q[0] = add(q[0],box(F(1,2)))
p = [box(1)]+[O]*T
for h in range(1,2*J):
    p = [byint(add(times(x,h+1),p[k-1] if k else O),N)
         for k,x in enumerate(p)]
    if h%2:
        c = box(bf[(h+1)//2])
        q = [add(x,mul(c,y)) for x,y in zip(q,p)]
z = [O]*(T+1)
for n in range(1,N):
    z = [add(x,y) for x,y in zip(z,power_jet(n))]
pn = power_jet(N)
for k in range(T+1):
    for i in range(k+1):
        z[k] = add(z[k],mul(q[i],pn[k-i]))

# On |t|=1 the periodic Bernoulli remainder is bounded using
# |B_(2J)({x})|/(2J)! <= 4/6^(2J), |(s)_(2J)| <= (2J+2)!/2,
# and integral_N^infty x^(-Re(s)-2J) dx <= N^(-2J)/(2J).
# The remainder is analytic across t=-1; Cauchy bounds every jet error.
h = 2*J
err = box(F(4*factorial(h+2),2*h*(6*N)**h))[1]
z = [widen(x,err) for x in z]

def zeta_integer(s):
    v = O
    for n in range(1,N):
        v = add(v,box(F(1,n**s)))
    c = F(N,s-1)+F(1,2)
    for j in range(1,J+1):
        l = 2*j-1
        c += bf[j]*F(factorial(s+l-1),factorial(s-1)*N**l)
    e = F(4*factorial(s+h-1),factorial(s-1)*(s+h-1)*6**h*N**(s+h-1))
    return widen(add(v,box(c/N**s)),box(e)[1])

# u = Taylor jet of zeta'/zeta at 2; enforce z*u = z'.
u = []
for k in range(K+1):
    x = times(z[k+1],k+1)
    for j in range(1,k+1):
        x = add(x,neg(mul(z[j],u[k-j])))
    u.append(quo(x,z[0]))

# For k>=1 the other terms of D are the two rational log derivatives
# and psi(1+t/2)/2. The constant -log(pi)/2 does not enter.
d = [None]
for k in range(1,K+1):
    m = 2**(k+1)
    rat = box((-1)**k*(1+F(1,m)))
    psi = byint(times(zeta_integer(k+1),(-1)**(k+1)),m)
    d.append(add(u[k],add(rat,psi)))
v = {}
for n in range(1,K+1):
    x = O
    for k in range(1,n+1):
        x = add(x,times(d[k],3**k*comb(n-1,k-1)))
    v[n] = x

def hiabs(x): return max(-x[0],x[1])
def loabs(x): return max(0,x[0],-x[1])
def fmt(x,scale=10**10):
    return (x[0]*scale//B,ceildiv(x[1]*scale,B))
threshold = F(13813245,10**8)  # certified lower bound for 2D(2), turn 1
assert all(F(hiabs(x),B)<threshold for x in v.values())
for n in (1,2,3,4,8,16,32,64,128):
    print(n,fmt(v[n]),'/ 10^10')
winner = max(v,key=lambda n: hiabs(v[n]))
assert all(loabs(v[winner])>hiabs(x) for n,x in v.items() if n!=winner)
print('largest modulus attained uniquely at',winner)
print('negative coefficients:',sum(x[1]<0 for x in v.values()))
print('unresolved signs:',sum(x[0]<=0<=x[1] for x in v.values()))
print('all 128 strictly below the threshold; maximum enclosure width < 2^',
      max(x[1]-x[0] for x in v.values()).bit_length()-640,sep='')
```
