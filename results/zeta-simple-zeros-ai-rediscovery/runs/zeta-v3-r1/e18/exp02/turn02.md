```python
from math import factorial
from mpmath import iv

iv.dps = 44
I = iv.mpf
u = iv.log(2)
J = 32
one = (I(1), I(0), I(0), I(0))

def mul(x, y):
    v,a,b,d = x
    w,e,f,g = y
    return (v*w, a*w+v*e, b*w+v*f, d*w+a*f+b*e+v*g)

def scale(c, x):
    return tuple(c*t for t in x)

# For fixed j, Mertens' theorem gives the limiting local generating function
# exp(-B_j(b) X - B_j(a) Y + log(2) XY), where
# B_j(s) = integral_{h/2}^h exp(-s*t) dt/t, h=2^(-j)/16.
# Normalize by the block's Mertens product, which tends to 1/2.
def B_jet(h, s):
    B, dB = u, I(0)
    # Integrate degree-24 Taylor polynomials for exp(-s*t) against dt/t and -dt.
    for n in range(25):
        if n:
            B += (-s)**n*(h**n-(h/2)**n)/(n*factorial(n))
        dB -= (-s)**n*(h**(n+1)-(h/2)**(n+1))/((n+1)*factorial(n))
    # |s|=1; u and the interval length are both less than 1.
    err = I([-1,1])*iv.exp(h)*h**25/factorial(25)
    return B+err, dB+err

def capped(j, s):
    K = j+2
    B, dB = B_jet(I(1)/(16*2**j), s)
    # q_n(x) = sum_{i<=n} (-B(x))^i/i!, q'_n=-B' q_{n-1}.
    q = [I(1)]
    term = I(1)
    for n in range(1,K+1):
        term *= -B/n
        q.append(q[-1]+term)
    out = [I(0) for _ in range(4)]
    for k in range(K+1):
        n = K-k
        val, der = q[n], -dB*q[n-1] if n else I(0)
        for i,t in enumerate((val**2,val*der,der*val,der**2)):
            out[i] += 2*(u**k/factorial(k))*t
    return tuple(out)

# Tail of the NORMALIZED LIMIT product, uniformly for |a|,|b|<=2.
# For h<=1/16, |B_j|<=u*exp(2h)<1 and |B_j-u|<=2h*exp(2h)*u<=2h.
# The full normalized factor is exp(2u-B_j(a)-B_j(b)), hence differs
# from 1 by <=4h exp(4h)<=6h. Removing i>K or j>K costs at most
# 4*exp(3)*2^(K+1)/(K+1)! (factorial-moment bound on absolute coefficients).
# Successive factorial bounds beyond J have ratio <=2/(J+4).
tail_sum = (6*I(2)/(16*2**J) +
            4*iv.exp(3)*I(2)**(J+3)/factorial(J+3)/(1-I(2)/(J+4)))
err = (iv.exp(tail_sum)-1).b
print("Uniform |tail-1| and Cauchy first/mixed derivative error:", err)
assert err < I("1e-8")
noise = I([-1,1])*err

def diagonal(s):
    out = scale(16*iv.exp(-iv.euler),one)
    for j in range(J):
        out = mul(out,capped(j,s))
    # Both closed unit discs about +1 or -1 are in |s|<=2.
    return mul(out,(1+noise,noise,noise,noise))

def pole_jet():
    minus = diagonal(-1)
    v,a,b,d = diagonal(1)
    dual = (v,-b,-a,d)
    e = iv.exp(2)
    sub = mul((e,-e,-e,e),dual)
    s = I(-2)
    return mul(tuple(x-y for x,y in zip(minus,sub)),
               (1/s,-1/s**2,-1/s**2,2/s**3))

M = pole_jet()
print("Limit L*D(-1/L,-1/L), with derivatives in scaled shifts:", diagonal(-1))
print("Pole model jet at a=b=-1:", M)
assert M[3] > 0
best = -(M[1]+M[2])/(2*M[3])
ratio = (M[0]-(M[1]+M[2])**2/(4*M[3]))/iv.exp(1)
print("Optimal affine slope:", best)
print("Minimum pole model divided by exp(1):", ratio)
assert ratio > 2
```
