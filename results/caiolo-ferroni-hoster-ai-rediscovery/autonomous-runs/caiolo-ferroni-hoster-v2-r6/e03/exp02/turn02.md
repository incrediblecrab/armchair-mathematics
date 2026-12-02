```python
import sympy as S
from itertools import combinations
from math import comb, factorial

h, n, t, q, m, lam, d, s, k = S.symbols("h n t q m lam d s k")
def ch(z, j):
    return S.prod(z-i for i in range(j))/S.Integer(factorial(j))

# Local flag h-numbers for the three proper subset ranks below a coatom.
# Splitting beta(T union {4}) at rank 4 gives sum_H beta_h(T)-beta_n(T).
def local_beta(T):
    result = 0
    for j in range(len(T)+1):
        for U in combinations(T, j):
            f = 1 if not U else ch(h, U[-1])*S.prod(
                comb(b, a) for a,b in zip(U, U[1:]))
            result += (-1)**(len(T)-j)*f
    return S.factor(result)
F = tuple(local_beta(T) for T in [(1,2,3),(2,3),(1,3),(1,2),(2,)])
K = S.Matrix([F[0],sum(F[1:4]),F[4]])
print("local (A,u,v,w,C):", F)
assert all(S.expand(a-b)==0 for a,b in zip(
    K,[ch(h-1,3),4*ch(h,3)-2*h+3,ch(h,2)-1]))

# Interpolate local flag contributions in the binomial basis.
M = [q**4-q+m]+[ch(q,j)*q**(4-j)*m**j for j in (1,2,3)]
L = ch(q*m,4)-ch(q,4)*m**4
def sum_flags(f):
    b = [sum((-1)**(j-i)*comb(j,i)*f.subs(h,i) for i in range(j+1))
         for j in range(4)]
    return S.expand(sum(a*z for a,z in zip(b,M))+L*f.subs(h,4)-f.subs(h,q*m))
rows = [sum_flags(f) for f in F]
lead = [S.factor(S.Poly(f.subs(m,lam*q),q).nth(7)) for f in rows]
print("leading q^7 coefficients (A,u,v,w,C):", lead)
A,B,C = rows[0],sum(rows[1:4]),rows[4]
def first_two(f):
    p = S.Poly(f.subs(m,(8*q-d)/9), q)
    assert p.degree()==7
    return p.nth(7),p.nth(6)
(a,aa),(b,bb),(c,cc) = map(first_two,[A,B,C])
R0 = S.factor(b**2/(4*a*c))
print("R0 and coefficient of 1/q for m=(8q-d)/9:",
      R0, S.factor(R0*(2*bb/b-aa/a-cc/c)))

# Try to upgrade the asymptotic 28/5 bound to a finite bound using
# B >= z*A + (28/(5*z))*C, z=4+e/n. Test h=4 separately; for h>=5
# normalized hyperplane differences telescope via the following increments.
def K_at(z):
    return K.subs(h,z)
Lvec = ((t+1)*K_at(t)-(t-3)*K_at(t+1)).applyfunc(S.factor)
D4num = ch(n,4)*K_at(4)-K_at(n)
print("telescoping increment:", list(Lvec))
def gap(v,e):
    a,b,c = v
    return 5*n*(4*n+e)*b-5*(4*n+e)**2*a-28*n**2*c
for e in (8,10,12):
    p4 = S.factor(gap(D4num,e))
    p = S.Poly(S.cancel(p4/(n-4)).subs(n,5+s),s)
    # Here n>=t+1, t>=5. All substitutions are simultaneous via two steps.
    bivar = S.Poly(gap(Lvec,e).subs(n,t+1+k).subs(t,5+s),k,s)
    print("e",e,"D4 gap/(n-4), n=5+s:",p.as_expr(),
          "min nonzero increment coefficient", min(bivar.coeffs()),
          "increment constant",bivar.coeff_monomial(1))
    if min(p.coeffs())>0 and min(bivar.coeffs())>0:
        print("strict certificate; ascending k rows:",
              [S.factor(S.expand(bivar.as_expr()).coeff(k,i))
               for i in range(bivar.degree(k)+1)])
        break
```
