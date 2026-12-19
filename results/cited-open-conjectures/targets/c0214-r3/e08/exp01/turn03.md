```python
from fractions import Fraction as Q
from itertools import accumulate
from math import comb
from sympy import symbols, expand, factor

t = symbols("t")
L = t*(t+1)**2*(t+2)
back = lambda f: expand(f-f.subs(t,t-1))
print("2x2 corner, first and second backward differences:",
      L, factor(back(L)), factor(back(back(L))), flush=True)

def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def signed_rows(lam, mu):
    r, s = len(mu), len(lam)
    rows = {}
    for j in range(2,s+1):
        c, e = lam[j-1], r+1-j
        p = [0]*lam[0]
        v = 1
        for h in range(c):
            p[c-1-h] = v
            v = (-v*(e-h))//(h+1)
        for i in range(2,j):
            b = mu[i-2] if i<=r+1 else 1
            if c>=b:
                v = comb(c-b+j-i,j-i)
                for h,x in enumerate(rows[i]):
                    p[h] -= v*x
        rows[j] = trim(p)
    return [[(-1)**(r+i)*v for v in rows[i]] for i in range(r+2,s+1)]

def integrate(p,r,a):
    # Integral of q^r u^a (1-2u) p(q), q=1-u.
    return sum((Q(v*(r+h-a), (a+r+h+1)*(a+r+h+2)*comb(a+r+h,a))
                for h,v in enumerate(p) if v), Q(0))

def symmetry_certificate(p):
    # Solve p(q)=(1-q) sum_d c_d [q(1-q)]^d over Z.
    a = list(accumulate(p))
    if a and a[-1]:
        return None
    a = trim(a[:-1])
    coeff = [0]*((len(a)+1)//2)
    while a:
        deg = len(a)-1
        if deg%2:
            return None
        d = deg//2
        v = coeff[d] = (-1)**d*a[-1]
        for j in range(d+1):
            a[d+j] -= v*(-1)**j*comb(d,j)
        trim(a)
    return tuple(coeff)

original_matches = original_total = reflected_zero = reflected_total = symmetric = 0
first_exception = None
for m in range(6,25):
    N = 2*m
    A = tuple(range(N,0,-2))
    def comp(p):
        return tuple(j for j in range(N,0,-1) if j not in p)
    def B(h):
        return Q(1,N*comb(N-1,h))
    for nu in ((),(1,),(2,)):
        r = len(nu)
        for i,p in enumerate(signed_rows(A,nu),r+2):
            v = integrate(p,r,N-r-1)
            original_total += 1
            original_matches += (v==B(i-1)-B(i-2))
        certs = []
        for i,p in enumerate(signed_rows(comp(nu),comp(A)),m+2):
            v = integrate(p,m,m-1)
            c = symmetry_certificate(p)
            certs.append(c)
            reflected_total += 1
            reflected_zero += (v==0)
            symmetric += (c is not None)
            if (v!=0 or c is None) and first_exception is None:
                first_exception = (m,nu,i,str(v),p)
        if m==6:
            print("m=6 reflected nu",nu,
                  "coefficients by pivot in powers of z=u(1-u), after dividing signed row by u:",
                  certs, flush=True)
print("m=6..24, original integrated singleton = B(i-1)-B(i-2):",
      original_matches,"of",original_total)
print("reflected integrated singleton zero:",reflected_zero,"of",reflected_total,
      "| reflected rows with symmetry certificate:",symmetric,"of",reflected_total,
      "| first exception:",first_exception)
```
