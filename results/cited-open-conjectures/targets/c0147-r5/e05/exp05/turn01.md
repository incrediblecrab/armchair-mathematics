```python
from math import prod
from sympy import Poly, ZZ, symbols

q = symbols("q")
Q = Poly(q, q, domain=ZZ)
one = Q**0
zero = Q - Q
mu, lam = (15, 4, 2), (8, 7, 4, 2)
muc, lamc = (14, 12, 1), (8, 8, 6, 4, 1)

def br(n):
    return Poly.from_list([1] * n, gens=q, domain=ZZ)

def cell_product(shape):
    return prod((br(w-j+1 + 2*sum(v >= j for v in shape[i+1:]))
                 for i, w in enumerate(shape) for j in range(1, w+1)), start=one)

def nominal_degree(shape):
    return sum(w-j + 2*sum(v >= j for v in shape[i+1:]) + 1
               for i, w in enumerate(shape) for j in range(1, w+1))

# In the three-variable solve, y1 has maximum exponent 8+7=15.
# Attaining it fills the first two rows with the first two letters;
# their Schur weight is s_(8,7)(1,q)=q^7[2]. The remaining shape is (4,2).
# Only P_(15,6,0), P_(15,5,1), P_(15,4,2) enter this slice.
# By interlacing, [y1^15]P_(15,a,b)=P_(a,b) in the two remaining variables.
def h(r, i):
    # [x^(r-i)y^i] h_r(x,qx,y,qy)
    return br(r-i+1)*br(i+1) if 0 <= i <= r else zero

def hh(r, s, j):
    return sum((h(r,i)*h(s,j-i) for i in range(j+1)), zero)

A0, A1, A2 = [hh(4,2,j)-hh(5,1,j) for j in range(3)]

# Lemma 3.6 gives [x^(r-i)y^i]P_(r)=[r-i+1][i+1]/[r+1],
# and P_(a,b)=(xy)^b P_(a-b). Clear the triangular solve's denominator.
den = br(5)*br(7)
U = (den*A2 - br(5)*br(3)*br(5)*A0
     - br(2)*br(4)*(br(7)*A1 - br(2)*br(6)*A0))
F, rem = (Q**7 * br(2) * cell_product(mu) * U).div(den, auto=False)
print("first division remainder:", rem.as_expr())
assert rem.is_zero

top = prod((br(j) for j in range(7,15)), start=one)
bot = br(2)*br(19)
assert cell_product(muc)*bot == cell_product(mu)*top
assert tuple(16-a for a in reversed(mu)) == muc
assert tuple(8-a for a in reversed(lam+(0,0)) if a != 8) == lamc
G, rem = (Q**3 * F * top).div(bot, auto=False)
print("complement division remainder:", rem.as_expr())
assert rem.is_zero

print("U in ascending powers:", list(reversed(U.all_coeffs())))
print("U factorization:", U.factor_list()[0],
      [(p.as_expr(), e) for p,e in U.factor_list()[1]])
for shape, target, f in [(mu,lam,F), (muc,lamc,G)]:
    D = nominal_degree(shape)
    assert f.degree() <= D
    a = [int(f.nth(j)) for j in range(D+1)]
    occupied = [j for j,c in enumerate(a) if c]
    print("mu, lambda, nominal D:", shape, target, D)
    print("occupied range:", (min(occupied), max(occupied)) if occupied else None)
    print("positive, zero, negative:", sum(c>0 for c in a), a.count(0), sum(c<0 for c in a))
    print("reciprocal:", a == a[::-1], "central (degree,value):", (D//2,a[D//2]))
    print("end samples:", a[min(occupied):min(occupied)+6] if occupied else [])
    print("negative certificates:", [(j,c) for j,c in enumerate(a) if c < 0])
```
