```python
from functools import cache
from math import comb, factorial
import sympy as S

@cache
def G(q, e, k):
    if k < 0 or k > e:
        return 0
    if k == 0:
        return 1
    return G(q, e-1, k-1) + q**k * G(q, e-1, k)

def h(q, n):
    # For rank gap d, only reversed-characteristic coefficients of
    # degrees < d enter the reduced kernel; this works also at the top.
    def kernel(e, c, d):
        p = G(q, e, 1)
        w = (1, -p-c, q*G(q, e, 2) + p*c + comb(c, 2))
        return [(-1)**(d+1)*sum(w[:k+1]) if k < d else 0
                for k in range(3)]

    H = {}
    for r in range(5, -1, -1):
        for b in range(min(r, n)+1):
            a = r-b
            v = kernel(6-a, n-b, 6-r)  # unique top, H[top,top]=1
            for (i, j), t in H.items():
                if i < a or j < b or i+j <= r:
                    continue
                m = G(q, 6-a, i-a)*comb(n-b, j-b)
                k = kernel(i-a, j-b, i+j-r)
                for z in range(3):
                    v[z] += m*sum(k[l]*t[z-l] for l in range(z+1))
            H[a,b] = v
    v = H[0,0]
    mu = -sum((-1)**(a+b)*q**comb(a,2)*G(q,6,a)*comb(n,b)
              for a,b in H)
    assert v[0] == mu and (n != 0 or mu == q**15)
    return v

def differences(v):
    while v:
        yield v[0]
        v = [y-x for x,y in zip(v,v[1:])]

N, U = S.symbols("n u")
def falling(z, k):
    return S.Poly(S.prod(z-i for i in range(k)), z)

basis = [falling(N,k)*(120//factorial(k)) for k in range(6)]
def slice_D(q):
    samples = [h(q,n) for n in range(6)]
    A,B,C = [sum((c*p for c,p in zip(differences(col),basis)), S.Poly(0,N))
             for col in zip(*samples)]
    assert [p.eval(11) for p in (A,B,C)] == [120*t for t in h(q,11)]
    return (B-5*A)**2 - 4*A*(C-3*B+5*A)  # 14400 D

# Each flag count has q-degree <= 5+4+3+2+1 and n-degree <= 5.
# Thus D has q-degree <= 30. Non-prime-power interpolation nodes
# evaluate the same formal Gaussian-binomial polynomials.
rows = [slice_D(q) for q in range(2,33)]
qbasis = [falling(U,k).set_domain(S.QQ).mul_ground(S.Rational(1,factorial(k)))
          for k in range(31)]
coeff = []
for j in range(11):
    dif = list(differences([p.nth(j) for p in rows]))
    coeff.append(sum((c*b for c,b in zip(dif,qbasis)), S.Poly(0,U,domain=S.QQ)))

for q in (37, 256):
    direct = slice_D(q)
    assert all(c.eval(q-2) == direct.nth(j) for j,c in enumerate(coeff))

print("h(2,0), D(2,0):", h(2,0), rows[0].eval(0)//14400)
print("14400 D(2,n), ascending coefficients:", [rows[0].nth(j) for j in range(11)])
print("14400 D(2+u,n): for each n-degree, (u-degree, min nonzero coefficient, #negative)")
print([(p.degree(), min(p.coeffs(),default=0), sum(1 for c in p.coeffs() if c<0))
       for p in coeff])
print("constant and leading n coefficients:", coeff[0].eval(0), coeff[-1].as_expr())

if any(c < 0 for p in coeff for c in p.coeffs()):
    for q in (2,3,4,5,7,8,9,16,31,64,127,256,1024,65536):
        p = slice_D(q)
        if all(c >= 0 for c in p.all_coeffs()):
            print(q, "positive throughout n>=0 by coefficients")
        else:
            roots = p.intervals(inf=0, eps=S.Rational(1,100))
            print(q, "isolating intervals and multiplicities:", roots,
                  "sign at 0 and +infinity:", S.sign(p.eval(0)), S.sign(p.LC()))
```
