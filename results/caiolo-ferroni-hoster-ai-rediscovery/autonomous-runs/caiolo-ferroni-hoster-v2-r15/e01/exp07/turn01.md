```python
from functools import cache
from fractions import Fraction
from sympy import Poly, ZZ, Rational, symbols, primerange

z = symbols("z")
Q = Poly(z + 1, z, domain=ZZ)  # z = q - 1
one = Q**0
zero = 0 * one

@cache
def gauss(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gauss(n-1, k-1) + Q**k * gauss(n-1, k)

types = [(h, i, r-h-i) for r in range(6)
         for h in range(min(2, r)+1) for i in range(r-h+1)]

def count(T, U):
    h, i, j = T
    d, u, v = U
    if d > h or u > i or v > j:
        return zero
    return gauss(h,d)*gauss(i,u)*gauss(j,v)*Q**((h-d)*(u+v))

# Props. 4.6-4.7: F_T = -sum N (-1)^gap [gap+1]_x F_U.
# Eliminating F_top gives H_top with [gap]_x instead of [gap+1]_x.
# Only the first three x-coefficients are needed.
F = {(0,0,0): [one, zero, zero]}
for T in types[1:]:
    r = sum(T)
    f = [zero]*3
    for U, fu in F.items():
        g = r-sum(U)
        if g <= 0 or not (n := count(T, U)):
            continue
        w = (-1)**(g+1)*n
        for k in range(3):
            f[k] += w*sum(fu[max(0,k-g):k+1], zero)
    F[T] = f

weights = {}
for U, fu in F.items():
    g = 6-sum(U)
    c = [(-1)**(g+1)*sum(fu[max(0,k-g+1):k+1],zero) for k in range(3)]
    A = c[0]
    B = c[1]-5*A
    weights[U] = (A, B, c[2]-10*A-3*B)

def gamma(a,b):
    v = [zero]*3
    for U, w in weights.items():
        n = count((2,a,b),U)
        if n:
            for k in range(3):
                v[k] += n*w[k]
    return v

primepowers = sorted({int(p)**e for p in primerange(2,258)
                      for e in range(1,9) if int(p)**e <= 257})
ncert = nrootfree = 0
best = None
for b in range(2,13):
    for a in range(2,b+1):
        A,B,C = gamma(a,b)
        D = B*B-4*A*C
        if (a,b) == (2,2):
            assert [g.eval(0) for g in (A,B,C)] == [1,52,136]
            print("a=b=q=2: gamma, Delta", [g.eval(1) for g in (A,B,C,D)])
            print("a=b=2: gamma in q", [g.as_expr().subs(z,symbols("q")-1).factor()
                                        for g in (A,B,C)])
        if min(D.all_coeffs()) >= 0 and D.eval(0) > 0:
            ncert += 1
        else:
            roots = D.intervals(inf=0,eps=Rational(1,65536))
            if not roots and D.eval(0)>0:
                nrootfree += 1
            else:
                print("a,b; isolators for q>=1; sign at q=2",
                      a,b,[(l+1,h+1,m) for (l,h),m in roots],D.eval(1).sign()
                      if hasattr(D.eval(1),"sign") else int(D.eval(1)>0)-int(D.eval(1)<0))
                for q in primepowers:
                    if D.eval(q-1)<0:
                        print("COUNTEREXAMPLE a,b,q; gamma,Delta",a,b,q,
                              [g.eval(q-1) for g in (A,B,C,D)],flush=True)
                        raise SystemExit
        for q in (2,3,4,8,32,256):
            av,bv,cv = (int(g.eval(q-1)) for g in (A,B,C))
            ratio = Fraction(bv*bv,4*av*cv)
            if best is None or ratio < best[0]:
                best = (ratio,a,b,q,(av,bv,cv))
print("pairs certified by nonnegative coefficients in q-1 / other root-free:",ncert,nrootfree)
print("least B^2/(4AC) on sampled fields, with a,b,q,gamma:",best)
```
