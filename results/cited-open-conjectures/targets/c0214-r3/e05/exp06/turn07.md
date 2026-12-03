```python
from fractions import Fraction
from math import comb, factorial, lcm
import sympy as sp

def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def shape(m, a, w, q):
    s = a + 2*m + 5-q
    return (tuple(s+w-i for i in range(1, a+1)) + tuple(range(2*m+4, 3, -2)) + (3,2,1),
            tuple(s-i for i in range(1, a+1)) + tuple(range(2*m+1, 2, -2)))

def weight(w, h):
    return 2*C(w+h-3, h-1)-C(w+h-4, h-2)

def signed_minors(la, mu):
    r = len(la)
    D = {0: 1}
    for i in reversed(range(len(mu))):
        E = {}
        for j in range(i+1, r):
            c = C(la[j]-mu[i]+j-i-1, la[j]-mu[i])
            if not c:
                continue
            bit = 1 << j
            for mask, v in D.items():
                if not mask & bit:
                    n = mask | bit
                    E[n] = E.get(n, 0) + (-1)**((mask & (bit-1)).bit_count())*c*v
        D = {n:v for n,v in E.items() if v}
    M = {}
    for mask, v in D.items():
        fixed = [i for i in range(r) if mask >> i & 1]
        free = tuple(i for i in range(r) if not mask >> i & 1)
        M[free] = (-1)**sum(j-i for i,j in enumerate(fixed))*v
    return M

def slope_from_minors(la, M):
    r = len(la)
    col = lambda j,z: C(z+la[j]-r+j, la[j]-1)
    n = la[0] + max(la[j] for _,j,_,_ in M) + 3
    vals = []
    ab = ac = ad = bc = bd = cd = 0
    ta = tb = tc = td = 0
    for z in range(n+4):
        A = col(0, z)
        B = sum(v*col(j,z) for (_,j,_,_),v in M.items())
        ab += A*tb-B*ta
        ac += A*tc-z*ta
        ad += A*td-ta
        bc += B*tc-z*tb
        bd += B*td-tb
        cd += z*td-tc
        ta, tb, tc, td = ta+A, tb+B, tc+z, td+1
        if z >= 2:
            vals.append(ab*cd-ac*bd+ad*bc)
    assert vals[0] == 0
    assert sum((-1)**k*comb(n+1,k)*v for k,v in enumerate(vals)) == 0
    L = lcm(*range(1,n+1))
    return Fraction(sum((-1)**(k-1)*comb(n,k)*(L//k)*vals[k] for k in range(1,n+1)),L)

def formulas(m, a, w, q):
    u, b = a+m, m+w+3-q
    d = u+b
    G = Fraction(4*factorial(u+3)*factorial(b)*(u+3*b+7),factorial(d+5))
    if (m,q) != (1,3):
        return G, G
    kr = Fraction((a+5)*(w+2)*(w-a-3), (a+w+8)*(a+w+9)*(a+3*w+11))
    T = sum(Fraction(4*weight(w,h)*factorial(d)*factorial(w+2+h)*(a-h),
                     factorial(d+w+h+4)) for h in range(1,a))
    return G*(1+kr)-T, G

counts = [0,0]
slopes = {}
for m in (1,2,3,4,7,11,23):
    for q in (2,3):
        for a in (1,2,3,5,8,12):
            for w in (q,q+1,q+3,11,23):
                p = (m,a,w,q)
                la, mu = shape(*p)
                u = a+m
                sig = (-1)**(u+1)
                coeff = {u:sig,u+1:-sig}
                if (m,q) == (1,3):
                    coeff[a] = -sig
                    for h in range(1,a):
                        coeff[a-h] = sig*(-1)**(h-1)*weight(w,h)
                expected = {(0,j,u+2,u+3):v for j,v in coeff.items()}
                actual = signed_minors(la,mu)
                assert actual == expected, p
                x,G = formulas(*p)
                assert slope_from_minors(la,actual) == x > 0, p
                counts[(m,q)==(1,3)] += 1
                slopes[p] = x
print("signed cofactor patterns and exact slopes verified, generic/exceptional:", counts)

# At t=0 the derivative of sum_{j=0}^{t-1} binom(j,d)binom(j,e)
# has generating series log((1+X)(1+Y))/(X+Y+XY).
# It is also int_0^1 1/((1+X*s)(1+Y*(1-s))) ds, by partial fractions.
# Shifting the summation argument by b changes no derivative if b<=min(d,e),
# because the product has double zeros at 0,...,b-1.
def lagrange(v):
    n = len(v)-1
    return sum(Fraction((-1)**(i-1)*comb(n,i)*(v[i]-v[0]),i) for i in range(1,n+1))
num = 0
for d in range(2,15):
    for e in range(1,d):
        for b in (0,e):
            vals = [0]
            for i in range(d+e+2):
                j=i+b
                vals.append(vals[-1]+C(j,d)*(2*C(j,e+1)+C(j,e)))
            want = Fraction((-1)**(d+e)*factorial(d)*factorial(e)*(d-e),factorial(d+e+2))
            assert lagrange(vals) == want
            num += 1
print("extra-column derivative identity:",num,"independent checks")

a,w,A,W=sp.symbols("a w A W")
kr=(a+5)*(w+2)*(w-a-3)/((a+w+8)*(a+w+9)*(a+3*w+11))
ur=((a-1)*(w+2)*(w+3)*(2*a+w+12) /
    ((a+2*w+7)*(a+w+8)*(a+4)*(a+3*w+11)))
D=(a+w+8)*(a+w+9)*(a+3*w+11)*(a+2*w+7)*(a+4)
for c in (sp.Rational(4,5),sp.Rational(5,6)):
    N=sp.cancel(D*(1+kr-ur-c))
    for label,par in (("whole quadrant",{a:A+1,w:W+3}),
                      ("a-1 >= w-3",{a:A+W+1,w:W+3}),
                      ("w-3 >= a-1",{a:A+1,w:A+W+3})):
        P=sp.Poly(N.subs(par),A,W)
        print("bound",c,label,"terms",len(P.terms()),"least coefficient",
              min(P.coeffs()),"constant",P.TC())

# For the exceptional cofactor recurrence, multiplication by (1+X)^(w-1)
# must reproduce (1+X)^2-1 through degree a-1.
for w in range(3,27):
    for n in range(1,60):
        assert sum((-1)**(h-1)*weight(w,h)*C(w-1,n-h) for h in range(1,n+1)) == C(2,n)
print("exceptional cofactor recurrence verified through h=59, 3<=w<=26")
```
