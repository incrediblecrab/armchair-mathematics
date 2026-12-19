```python
import sympy as sp
from math import gcd, isqrt, lcm
from functools import reduce

s,w,v = sp.symbols("s w v")

# Search symmetric stable products X^a (Y+Z)^b. Vary the pencil as well
# as a:b: a collision need not start at the stationary pencil w=1+a/b.
# Remove X^(a-1)(Y+Z)^(b-2); for b=1 this introduces a harmless real zero.
def quartic(a,b,p):
    A = 1+(2+2*p)*a
    B = 3*p+(3+4*p)*b
    C = a*(2*a+1-2*p)
    D = 4*b*(2-p+2*a)
    E = 8*b*(b-1)
    return (8*A+4*B+4*C+2*D+E, 8*A+8*B+2*D+2*E,
            4*B+E, -(4*C+2*D+E), -(2*D+2*E), -E)

def coeffs(q,t):
    A,B,C1,C0,D,E = q
    return (A,B*t,C1*t*t+C0,D*t,E*t*t)

def disc4(a,b,c,d,e):
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return (4*I**3-J**2)//27

# The discriminant is even in w, vanishes at w=0, and has w-degree <=10.
# Thus five evaluations reconstruct disc(w)/w^2 exactly as a quartic in v=w^2.
inv = sp.Matrix([[j**(2*i) for i in range(5)] for j in range(1,6)]).inv()
den = lcm(*(int(x.q) for x in inv))
imat = [[int(den*inv[i,j]) for j in range(5)] for i in range(5)]
def dpoly(q):
    ds = [disc4(*coeffs(q,j))//(j*j) for j in range(1,6)]
    co = [sum(x*y for x,y in zip(row,ds)) for row in imat]
    g = reduce(gcd,co)
    assert g and sum(co[i]*36**i for i in range(5))*36 == den*disc4(*coeffs(q,6))
    return [c//g for c in co]

def negative_witness(co):
    if all(c>=0 for c in co):
        return None
    F = sp.Poly.from_list(co[::-1],v,domain=sp.ZZ)
    boxes = F.intervals(inf=0,eps=sp.Rational(1,4096))
    left = sp.Integer(0)
    for right in [box for box,m in boxes]+[(None,None)]:
        high = right[0] if right[0] is not None else left+4+4*left
        if high>left and F.eval((left+high)/2)<0:
            den = 1
            while True:
                num = isqrt(int(sp.floor(left*den*den)))+1
                t = sp.Rational(num,den)
                if t*t < high:
                    assert F.eval(t*t)<0
                    return t
                den += 1
        if right[1] is not None:
            left = right[1]
    return None

for p in (0,1):
    checked = 0
    for n in range(2,308):
        bad = []
        for a in range(1,n):
            b = n-a
            q = quartic(a,b,p)
            co = dpoly(q)
            t = negative_witness(co)
            checked += 1
            if t is not None:
                f = sp.Poly.from_list(coeffs(q,t),s,domain=sp.QQ).clear_denoms(convert=True)[1].primitive()[1]
                sf = f.sqf_part()
                seq = sf.sturm()
                def variations(e):
                    z = [sp.sign(g.LC())*e**g.degree() for g in seq]
                    return sum(x!=y for x,y in zip(z,z[1:]))
                bad.append((a,b,t,f.all_coeffs(),variations(-1),variations(1),
                            co,sp.factor(f.discriminant())))
        if bad:
            print("parity",("even","odd")[p],"first failing degree",n,
                  "positive exponent pairs checked through that degree",checked,
                  "failing pairs",[(r[0],r[1]) for r in bad],flush=True)
            print("first witness (a,b,w,primitive pencil,V-,V+,",
                  "[v^j]primitive(disc/w^2),disc of primitive pencil):",bad[0],flush=True)
            break
```
