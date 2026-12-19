```python
from math import comb, factorial, prod
from fractions import Fraction
from collections import Counter

M, K, H = 24, 126, 240
D = K + M + 3
fac = [factorial(i) for i in range(151)]
def df(d):
    return prod(range(1, d + 1, 2))

def mul(f, g):
    # Taylor jets in t: entry m is the m-th derivative, not its coefficient.
    return [sum(comb(m, r)*f[r]*g[m-r] for r in range(m+1))
            for m in range(M+1)]

# U[d][m] = d_x^d d_t^m u(0,0), specializing hbar^2 to H.
# Homogeneity recovers each genus separately after this specialization.
U = [[0]*(M+1) for _ in range(D)]
for d in range(1, M+2):
    U[d][d-1] = fac[d-1]*df(2*d-3)
c = [0, H//12]
for h in range(2, (M+1)//3+1):
    s = sum(c[i]*c[h-i] for i in range(1,h))
    assert s % 2 == 0
    c.append(s//2 + H//12*(5*h-6)*(5*h-4)*c[-1])
for h in range(1,len(c)):
    v = c[h]
    for m in range(3*h-1,M+1):
        d = m-(3*h-1)
        U[d][m] = fac[m]*v
        v *= 5*h-1+2*d

# b_k=(2k-1)!! F_{x,t_{k-1}}, b_0=1. For positive x-jet order
# use b_k' = 2u b_{k-1}' + u' b_{k-1} + (H/4)b_{k-1}'''.
kernel = {}
for d in range(1,K+M+1):
    for m in range(M+1):
        row = []
        for j in range(min(d,m+1)+1):
            w = ((2*comb(d-1,j) if j<d else 0)
                 + (comb(d-1,j-1) if j else 0))
            for r in range(max(0,j-1),m+1):
                if U[j][r]:
                    row.append((d-j,m-r,w*comb(m,r)*U[j][r]))
        kernel[d,m] = row

# Zero x-jet at positive t order: differentiate F_{x,t_2}=R_3
# in t_{k-1}, i.e. apply the linearization of R_3 to b_k'.
u2 = mul(U[0],U[0])
assert all(z%2 == 0 for z in u2)
A = [v//2 + H//12*w for v,w in zip(u2,U[2])]
B = [H//12*v for v in U[1]]
C = [H//12*v for v in U[0]]
old = [[0]*(M+1) for _ in range(D)]
old[0][0] = 1
jets = [old[:3]]
for k in range(1,K+1):
    new = [[0]*(M+1) for _ in range(D)]
    for d in range(1,k+M+1):
        lo = max(0,d-k)
        for m in range(lo+(d-k-lo)%3,M+1,3):
            new[d][m] = H//4*old[d+2][m] + sum(
                w*old[e][s] for e,s,w in kernel[d,m])
    if k%3 == 0:
        h = k//3
        v,rem = divmod((H//24)**h*df(6*h-1),fac[h])
        assert rem == 0
        new[0][0] = v
    for m in range(1,M+1):
        if (k+m)%3 == 0:
            s = m-1
            new[0][m] = H**2//240*new[5][s] + sum(
                comb(s,r)*(A[r]*new[1][s-r]+B[r]*new[2][s-r]+C[r]*new[3][s-r])
                for r in range(s+1))
    if k == 1:
        assert new == U
    jets.append(new[:3])
    old = new

# KdV two-point matrix resolvent. For b(z)=sum b_k z^-k, the
# numerator over (z-w)^2 is (z+w-4u)b(z)b(w) -(z+w)
# - H/2*(b''(z)b(w)+b(z)b''(w)-b'(z)b'(w)).
def extract(m, S):
    g,r = divmod(S+m+1,3)
    assert r == 0
    def coeff(f,v):
        return sum(comb(m,j)*f[j]*v[m-j] for j in range(m+1))
    diagonal = {-1: jets[S+1][0][m]}
    for i in range(S//2):
        j = S-i
        f,fx,fxx = jets[i]
        v,vx,vxx = jets[j]
        diagonal[i] = (coeff(jets[i+1][0],v)+coeff(f,jets[j+1][0])
                       -4*coeff(mul(U[0],f),v)
                       -H//2*(coeff(fxx,v)+coeff(f,vxx)-coeff(fx,vx)))
    out = {}
    for a in range(S//2+1):
        b = S-a
        num = sum((a-i)*diagonal[i] for i in range(-1,a))
        out[a] = Fraction(num,H**g*df(2*a+1)*df(2*b+1))
    return out

assert extract(2,12)[4] == Fraction(27629,33177600)
assert extract(0,149)[0] == Fraction(1,24**50*fac[50]) if K >= 150 else True
assert extract(0,5)[2] == Fraction(29,5760)
I = extract(24,125)
def vp(n):
    assert n
    k = 0
    while n%5 == 0:
        k += 1
        n //= 5
    return k
def unit(x):
    n,d=x.numerator,x.denominator
    return n//5**vp(n)*pow(d//5**vp(d),-1,125)%125

hist = Counter()
rows = []
for a in range(62,2,-1):
    x = I[a]
    C_a = 24**50*fac[50]*15**24*df(2*a+1)*df(2*(125-a)+1)
    N = C_a*x
    assert N.denominator == 1
    N = N.numerator
    e = vp(x.denominator)-vp(x.numerator)
    hist[e] += 1
    rows.append((a,e,unit(x)))
    if a == 62 or e > 25:
        print("a, v5(C), v5(CI), CI mod 5^(v5(CI)+3), unit(I) mod 125:",
              a,vp(C_a),vp(N),N%5**(vp(N)+3),unit(x))
        print("I =", x)
print("denominator exponent histogram:", sorted(hist.items()))
print("(a, -v5(I), 5-adic unit mod 125):", rows)
```
