```python
from fractions import Fraction
from itertools import combinations
from math import prod

R = (-30, 3, 25, 30, 75)
G = (-1, 2, 3, 5, 7, 11)
K = 2250
def f(x):
    return prod(x-r for r in R)
def fp(x):
    return sum(prod(x-s for s in R if s != r) for r in R)

def sc(a,p):
    if not p:
        return int(a < 0)
    def integer(n):
        assert n
        v = 0
        while n % p == 0:
            n //= p
            v ^= 1
        if p == 2:
            return v | (2*(((n-1)//2) % 2)) | (4*(((n*n-1)//8) % 2))
        return v | (2*int(pow(n%p,(p-1)//2,p) == p-1))
    a = Fraction(a)
    return integer(a.numerator) ^ integer(a.denominator)

def hil(a,b,p):
    if not p:
        return a & b
    v,w = a&1,b&1
    e,t = (a>>1)&1,(b>>1)&1
    if p == 2:
        return (e*t + v*(b>>2) + w*(a>>2)) % 2
    return (v*w*((p-1)//2) + v*t + w*e) % 2

def local_witnesses(p):
    for r in R:
        yield f"W({r})", [r-s if r != s else fp(r) for s in R]
    def affine(x):
        if x not in R and sc(f(x),p) == 0:
            yield f"x={x}", [x-s for s in R]
    yield from affine(0)
    if p:
        for e in range(-2,12):
            step = Fraction(p)**e
            for r in R:
                for u in ((1,3,5,7) if p == 2 else range(1,p)):
                    yield from affine(r+step*u)

def insert(basis,z):
    while z:
        j = z.bit_length()-1
        if j not in basis:
            basis[j] = z
            return True
        z ^= basis[j]
    return False

basis = {}
for p,goal in ((0,2),(2,8),(3,12),(5,16),(7,19)):
    used = []
    for name,V in local_witnesses(p):
        s = [sc(a,p) for a in V]
        assert s[0]^s[1]^s[2]^s[3]^s[4] == 0
        row = sum(hil(sc(g,p),s[j]^s[4],p) << (6*j+l)
                  for j in range(4) for l,g in enumerate(G))
        if insert(basis,row):
            used.append((name, f"{row:06x}"))
        if len(basis) == goal:
            break
    assert len(basis) == goal
    print("place", p or "real", "independent local witnesses / global rows:",used)
print("upper bound:",24-len(basis)-4)

p,m,n = 17,289,46
E = [(1,62),(6,120)]
A = [47,273,186,229,144,1,113,21,42,46,32,137,279,170,84,189,109,0,156,150,35,137,10,44,237,240]
B = [80,119,113,2,41,11,171,6,281,214,12,259,134,192,86,261,201,184,194,72,170,171,1]

def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] = (c[i+j]+x*y) % m
    return c
def ev(a,x):
    return sum(c*pow(x,i,m) for i,c in enumerate(a)) % m
def deriv(a):
    return [i*a[i] for i in range(1,len(a))]

F = [1]
for r in R:
    F = mul(F,[-r,1])
T = [K % m]
for j in range(1,n):
    T.append(((F[j] if j < len(F) else 0)-sum(T[i]*T[j-i] for i in range(1,j)))*
             pow(2*K,-1,m) % m)
rows = [[int(i==j) for i in range(26)]+[T[j-i] if i<=j else 0 for i in range(23)]
        for j in range(n)]
rows += [[pow(x,i,m) for i in range(26)]+[y*pow(x,i,m)%m for i in range(23)]
         for x,y in E]
assert all(sum(c*v for c,v in zip(A+B,row)) % m == 0 for row in rows)
H = [[v%p for v in row[:-1]] for row in rows]
det = 1
for j in range(len(H)):
    i = next(i for i in range(j,len(H)) if H[i][j])
    if i != j:
        H[i],H[j] = H[j],H[i]
        det = -det
    pivot = H[j][j]
    det = det*pivot % p
    for i in range(j+1,len(H)):
        t = H[i][j]*pow(pivot,-1,p) % p
        H[i] = [(a-t*b)%p for a,b in zip(H[i],H[j])]
print("48x48 interpolation minor omitting B_22, determinant mod 17:",det%p)

shifts = []
for x,y in E:
    assert (y*y-f(x))%m == 0
    slope = fp(x)*pow(-2*y,-1,m)%m
    v = (ev(A,x)-y*ev(B,x))%m
    d = (ev(deriv(A),x)-y*ev(deriv(B),x)+slope*ev(B,x))%p
    assert v%p == 0 and d
    shifts.append(-(v//p)*pow(d,-1,p)%p)
    print("residual branch x, function/17, derivative, shift:",x,v//p,d,shifts[-1])
rhs = [0]*n+[A[-1]**2 % m]
for (x,y),d in zip(E,shifts):
    rhs = mul(mul(rhs,[-x,1]),[-(x+p*d),1])
a2,fb2 = mul(A,A),mul(F,mul(B,B))
assert [(v-(fb2[i] if i<len(fb2) else 0))%m for i,v in enumerate(a2)] == rhs
print("norm polynomial identity verified mod 289; residual abscissae:",
      [x+p*d for (x,y),d in zip(E,shifts)])
L = tuple(sum(d*x**j*pow(2*y,-1,p) for (x,y),d in zip(E,shifts))%p for j in (0,1))
beta = -L[0]*pow(L[1],-1,p)%p
print("log(46D)/17 mod 17:",L,"quintic beta:",beta,
      "sextic constant:",(57+150*beta)%p,"disk coefficients:",(-pow(2,-1,p)%p,pow(2,-1,p)))
```
