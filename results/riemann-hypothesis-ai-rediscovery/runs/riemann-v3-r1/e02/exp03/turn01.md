```python
from fractions import Fraction as F
from math import comb, factorial, isqrt
from functools import lru_cache

# Real intervals [lo/D, hi/D], with outward rounding using integers only.
D = 1 << 192
Z, U = (0, 0), (D, D)
def ceildiv(a, b): return -((-a) // b)
def rat(x):
    x = F(x)
    return (x.numerator * D // x.denominator,
            ceildiv(x.numerator * D, x.denominator))
def add(a, b): return (a[0]+b[0], a[1]+b[1])
def neg(a): return (-a[1], -a[0])
def divn(a, n): return (a[0]//n, ceildiv(a[1], n))
def mul(a, b):
    p = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return (min(p)//D, ceildiv(max(p), D))
def pad(a, k): return (a[0]-k, a[1]+k)
def cmul(a, b):
    return (add(mul(a[0], b[0]), neg(mul(a[1], b[1]))),
            add(mul(a[0], b[1]), mul(a[1], b[0])))

# 2 atanh(y), 0 <= y <= 1/3. Omitted tail <= 3*(1/3)^(2K+1).
K = 64
assert 3*D < 3**(2*K+1)
odd = [rat(F(1, 2*j+1)) for j in range(K)]
def logratio(y):
    u = rat(y)
    v = mul(u, u)
    h = Z
    for a in reversed(odd):
        h = add(a, mul(v, h))
    w = mul(u, h)
    return (2*w[0], 2*w[1]+1)

log2 = logratio(F(1, 3))
@lru_cache(None)
def logn(n):
    k = n.bit_length()-1
    m = 1 << k
    return add((k*log2[0], k*log2[1]), logratio(F(n-m, n+m)))

# exp(i*x) by Taylor enclosure followed by squaring.
L = 40
assert 2*D < 2**(L+1)*factorial(L+1)
def cis(x):
    k = 0
    while max(-x[0], x[1]) > D//2:
        x = divn(x, 2)
        k += 1
    a, b = U, Z
    for j in range(L, 0, -1):
        a, b = add(U, neg(divn(mul(x, b), j))), divn(mul(x, a), j)
    a, b = pad(a, 1), pad(b, 1)
    for _ in range(k):
        ab = mul(a, b)
        a, b = add(mul(a, a), neg(mul(b, b))), add(ab, ab)
    return a, b

# Exact rational complex arithmetic for the Euler–Maclaurin coefficients
# and for the final polygon.
def qa(a,b): return (a[0]+b[0], a[1]+b[1])
def qs(a,b): return (a[0]-b[0], a[1]-b[1])
def qm(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def sc(a,t): return (a[0]*t, a[1]*t)
p = 20
B = [F(1)]
for j in range(1, 2*p+1):
    B.append(-sum(comb(j+1,k)*B[k] for k in range(j))/(j+1))

def zetacenter(t, N):
    assert 10 < t and t+2*p+1 < N
    s = (F(1,2), t)
    sm1 = (F(-1,2), t)
    h = sc((sm1[0], -t), N/(sm1[0]**2+t*t))
    h = qa(h, (F(1,2), 0))
    u = (F(1), F(0))
    for j in range(1, 2*p):
        u = qm(u, ((s[0]+j-1)/N, t/N))
        if j % 2:
            h = qa(h, sc(u, B[j+1]/factorial(j+1)))
    H = (rat(h[0]), rat(h[1]))
    a, b = Z, Z
    mt = rat(-t)
    for n in range(1, N+1):
        r = isqrt(D*D//n)
        co, si = cis(mul(mt, logn(n)))
        v = (mul((r,r+1), co), mul((r,r+1), si))
        if n == N:
            v = cmul(v, H)
        a, b = add(a,v[0]), add(b,v[1])
    # |periodic B_(2p)|/(2p)! <= 4/6^(2p); every |s+j| <= N.
    # Integrating x^(-Re(s)-2p) gives |R| <= 4*N/6^(2p).
    rem = ceildiv(4*N*D, 6**(2*p))
    a, b = pad(a, rem), pad(b, rem)
    return ((F(a[0]+a[1],2*D), F(b[0]+b[1],2*D)),
            F(a[1]-a[0]+b[1]-b[0],2*D))

def certificate(seed):
    seed = F(seed)
    N = ceildiv(seed.numerator,seed.denominator)+2*p+4
    k = N.bit_length()+16
    delta = F(1,1 << k)
    m = round(seed/delta)
    t = m*delta
    a, ea = zetacenter(t,N)
    b, eb = zetacenter(t+delta,N)
    slope = qm(qs(b,a), (0,-1/delta))

    # On |s-(1/2+it)| <= 1/2, the same Euler–Maclaurin formula gives
    # |zeta| <= 4*N: Re(s)>=0, |s-1|>1, |s+j|<=N, and the sum of
    # absolute Bernoulli corrections in the bracket is <= 4/35.
    # Thus Taylor coefficients are <= 4*N*2^j. For |w|<=4*delta,
    # delta<=1/16, the affine Taylor remainder is <= 128*M*delta^2,
    # and using the vertical secant as derivative costs <= 32*M*delta^2.
    M = 4*N
    E = 160*M*delta**2 + 9*max(ea,eb)
    def image(x,y): return qa(a,qm(slope,(x*delta,y*delta)))
    poly = [image(1,-1), image(2,-1), image(2,1), image(1,1)]
    edges = []
    def cover(v,w,depth):
        mid = sc(qa(v,w),F(1,2))
        d = sc(qs(w,v),F(1,2))
        # One open half-plane containing the disk enclosing both the
        # segment of the polygon and the corresponding full zeta arc.
        if max(map(abs,mid)) > abs(d[0])+abs(d[1])+E:
            edges.append((v,w))
        else:
            assert depth < 16, "boundary enclosure inconclusive"
            cover(v,mid,depth+1)
            cover(mid,w,depth+1)
    for j in range(4):
        cover(poly[j],poly[(j+1)%4],0)
    wind = 0
    for (x,y),(X,Y) in edges:
        det = x*Y-X*y
        if y <= 0 < Y and det > 0: wind += 1
        if Y <= 0 < y and det < 0: wind -= 1
    print("k, m, N, certified segments, winding:", k,m,N,len(edges),wind,
          flush=True)

# Rectangles: [1/2+2^-k, 1/2+2*2^-k] x [(m-1)*2^-k, (m+1)*2^-k].
# Seeds merely choose heights; their accuracy is not a certificate premise.
for seed in ("14.13472514173469", "49.77383247767230", "236.5242296658162",
             "1419.422480945996", "7005.06286617", "9877.782654005501"):
    certificate(seed)
```
