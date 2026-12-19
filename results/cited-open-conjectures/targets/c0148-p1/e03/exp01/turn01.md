```python
from math import comb
from sympy import symbols, cancel, ZZ
from sympy.polys.rings import ring

# Generic three-variable branching computation. M stands for q^(a-3).
q, t, M = symbols("q t M")
psi3 = (1-t)*(1-q*M)/((1-q)*(1-M*t))
psi21 = (1-q*t**2)*(1-q**3*M*t)*(1-t)*(1+q)/(
    (1-q**2*t)*(1-q**2*M*t**2)*(1-q*t))
row3_s21 = (1+q)*(q-t)/(1-q**2*t)
row2_m11 = (1+q)*(1-t)/(1-q*t)
Pcoeff = psi3*row3_s21 + psi21 - row2_m11
factor = (1+q)*(1-t)*(q-t)*(1-q*M)*(1-q*M*t**2)/(
    (1-q)*(1-M*t)*(1-q*t)*(1-q**2*M*t**2))
assert cancel(Pcoeff-factor) == 0
print("Generic branching factorization: exact rational-function identity.")

# Independently compare every coefficient with the (5.1) three-term determinant.
R, Q = ring("Q", ZZ)
def prod(xs):
    p = R.one
    for x in xs:
        p = p*x
    return p

def br(m):
    assert m >= 1
    return sum((Q**i for i in range(m)), R.zero)

def compare(a, d):
    L = (a-1, 2, 1)
    E = comb(a-1, 2)+1
    e = [R.one] + [R.zero]*(a+1)
    for i in range(d):
        for j in range(min(i+1, a+1), 0, -1):
            e[j] = e[j] + Q**i*e[j-1]

    def skew(b):
        def entry(i, j):
            h = L[i]-b[j]-i+j
            return e[h] if h >= 0 else R.zero
        A, B, C = (entry(0,j) for j in range(3))
        D, F, G = (entry(1,j) for j in range(3))
        H, I, K = (entry(2,j) for j in range(3))
        return A*(F*K-G*I)-B*(D*K-G*H)+C*(D*I-F*H)

    H0 = skew((0,0,0))
    H1 = skew((1,0,0))*e[1]
    H2 = skew((2,0,0))*e[2] + skew((1,1,0))*(e[1]**2-e[2])
    T0 = prod(map(br,(a+2,a-1,d,d+1)))*H0
    T1 = Q**a*prod(map(br,(a,d-a,2,d)))*H1
    T2 = Q**(2*a-1)*prod(map(br,(d-a,d-a+1,2)))*H2
    actual = prod(br(i) for i in range(1,a-1))*(T0-T1+T2)
    predicted = Q**E*prod(br(i) for i in
        [2,a-2,d,d,d+1,2*d-a+2,2*d-a+2]+[d-j for j in range(a-3)])
    assert actual == predicted, (a,d)
    assert [min(k[0] for k in term)-E for term in (T0,T1,T2)] == [0,2,5]
    assert actual[(E+2,)] == comb(a+1,2)+4*a+9
    return E, actual.degree(), [int(actual[(E+i,)]) for i in range(3)]

count = 0
for a in range(5,13):
    for d in (a+1,a+2,2*a+1):
        result = compare(a,d)
        count += 1
        if d == a+1:
            print("a,d,lowest degree,highest degree,first three coefficients:",
                  a,d,*result)
print("Full polynomial identities checked:",count)
```
