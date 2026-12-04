```python
from fractions import Fraction as F
from math import factorial
import sympy as sp

z = (1 + sp.I) / 4
for p, expected in [(lambda x: 1, F(13, 32)), (lambda x: 1-x, F(-25, 2048))]:
    m = [sp.expand(sum(x**(j+1) * p(x)**2 for x in (1, z, z.conjugate())))
         for j in range(3)]
    D = m[0]*m[2] - m[1]**2
    assert D == expected
    print("toy:", m, "det =", D)

# Exact intervals: (l,h) denotes [l/S,h/S].
S = 2**240
def enc(x):
    q = F(x)*S
    return q.numerator//q.denominator, -((-q.numerator)//q.denominator)
def add(a,b): return a[0]+b[0], a[1]+b[1]
def neg(a): return -a[1], -a[0]
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    v = [x*y for x in a for y in b]
    return min(v)//S, -((-max(v))//S)
def scale(a,n): return (n*a[0],n*a[1]) if n >= 0 else scale(neg(a),-n)
def divn(a,n): return a[0]//n, -((-a[1])//n)
def recip(a):
    assert a[0] > 0
    return S*S//a[1], -((-S*S)//a[0])
def power(a,n):
    b = enc(1)
    while n:
        if n%2: b = mul(b,a)
        a = mul(a,a)
        n //= 2
    return b
def expI(a):
    r = 0
    while 4*max(map(abs,a)) > S << r: r += 1
    x = divn(a,2**r)
    assert 4*max(map(abs,x)) <= S
    b = enc(1)
    for k in range(48,0,-1):
        b = add(enc(1),divn(mul(x,b),k))
    # Taylor remainder <= 2*(1/4)^49/49! < 1/S.
    assert 2*S < 4**49*factorial(49)
    b = b[0]-1, b[1]+1
    for _ in range(r): b = mul(b,b)
    return b
def atan_inv(n):
    v = sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(64))
    return enc(v)[0], enc(v+F(1,129*n**129))[1]
pi = sub(scale(atan_inv(5),16),scale(atan_inv(239),4))

# Weights for the mean integral of the degree-(d-1) interpolant on [0,d-1].
def weights(d):
    poly = [1]
    for i in range(d):
        poly = [(poly[j-1] if j else 0) - i*(poly[j] if j<len(poly) else 0)
                for j in range(len(poly)+1)]
    for i in range(d):
        b = [0]*d
        b[-1] = poly[-1]
        for j in range(d-2,-1,-1): b[j] = poly[j+1]+i*b[j+1]
        den = (-1)**(d-1-i)*factorial(i)*factorial(d-1-i)
        yield sum(F(b[j]*(d-1)**j,den*(j+1)) for j in range(d))
W = list(weights(32))
assert all(sum(w*F(i,31)**k for i,w in enumerate(W)) == F(1,k+1)
           for k in range(32))
W = [enc(w/32) for w in W]

# H(1/2+z) = 1 + (z²-1/4) Σ J[k] z^(2k), for H=2ξ.
# Theta Mellin integral, with u=e^(2v):
# J[k] = 4 ∫₀∞ v^(2k)/(2k)! exp(v/2) Σ_{n≥1} exp(-π n² exp(2v)) dv.
J = [enc(0) for _ in range(8)]
for panel in range(64):
    for i,w in enumerate(W):
        v = enc(F(31*panel+i,32*31))
        v2 = mul(v,v)
        q = expI(neg(mul(pi,expI(scale(v,2)))))
        theta = enc(0)
        for n in range(1,6): theta = add(theta,power(q,n*n))
        term = mul(w,scale(mul(expI(divn(v,2)),theta),4))
        for k in range(8):
            J[k] = add(J[k],term)
            term = divn(mul(term,v2),(2*k+1)*(2*k+2))

# On each complex circle of radius 1/2 around [0,2], Re(exp(2v))>0.
# Each truncated integrand has modulus <= 20 exp(15/4) < 1000.
# Cauchy + interpolation remainder: integrated error <= 2000*(2/32)^32.
# For either truncation tail use v^(2k)/(2k)! <= exp(v). Substitution
# u=exp(2v) bounds each n-tail starting at u=Y>=1 by 2 exp(-πn²Y)/(πn²).
# Since exp(3)>16 and exp(4)>50, n>=6 costs <2^-143, v>=2 costs <2^-199.
err = F(2000,16**32) + F(1,2**143) + F(1,2**199)
e = enc(err)[1]
J = [(l-e,h+e) for l,h in J]
A = [sub(enc(1),divn(J[0],4))] + [sub(J[k-1],divn(J[k],4)) for k in range(1,8)]

# In y=z², A'(y)/A(y) = Σ (-1)^j m_j y^j (one node per folded pair).
L, m = [], []
for j in range(7):
    v = scale(A[j+1],j+1)
    for k in range(1,j+1): v = sub(v,mul(A[k],L[j-k]))
    L.append(mul(v,recip(A[0])))
    m.append(scale(L[-1],(-1)**j))

def show(name,v,digits):
    a,b = scale(v,10**digits)
    print(f"{name} in [{a//S}, {-((-b)//S)}] * 10^-{digits}")
for j,v in enumerate(m): show(f"m[{j}]",v,36)

t1,t2 = F(971330915547,2**36), F(1718733045626,2**36)
p = [F(1),-(t1**2+t2**2),t1**2*t2**2]
p2 = [enc(sum(p[i]*p[j] for i in range(3) for j in range(3) if i+j==k))
      for k in range(5)]
filtered = []
for j in range(3):
    v = enc(0)
    for k,b in enumerate(p2): v = add(v,mul(b,m[j+k]))
    filtered.append(v)
    show(f"filtered[{j}]",v,30)
D = sub(mul(filtered[0],filtered[2]),mul(filtered[1],filtered[1]))
show("filtered ξ determinant",D,30)
print("sign:", "+" if D[0]>0 else "-" if D[1]<0 else "unresolved")
```
