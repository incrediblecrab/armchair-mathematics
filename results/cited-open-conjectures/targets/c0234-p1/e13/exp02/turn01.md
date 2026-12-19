```python
from sympy import Poly, symbols

y = symbols("y")
def F(e):
    return Poly(e, y, modulus=7)

Y, one, zero = F(y), F(1), F(0)
w = (1,1,2,6,6,5,4,1,5,5,5,5,2,2,4,4,2,2,3,6,6,1,4)
A, P, c, D = one, zero, zero, one
for j, a in enumerate(w, 1):
    if j % 2:
        P, D = P+a*A, D+a*Y*c
    else:
        A, c = A+a*Y*P, c+a*D

cz = c.compose(Y+one)
coeffs = tuple(int(cz.nth(i)) % 7 for i in range(11))
assert A == (one-Y)**8 * (one-5*Y)**3
assert coeffs == (2,2,6,6,4,3,0,4,4,6,1)
assert A*D-Y*P*c == one and P+4*c == 4*Y**11
slopes = tuple(int((Y*(4*Y**11-8*c)).eval(t)) % 7 for t in (1,3))
print("c in Y-1:", coeffs, "branch slopes:", slopes)

a, p = A, P
peeled = []
for j in range(23, 0, -1):
    assert (a.degree(), p.degree()) == (j//2, (j-1)//2)
    num, den = (p.LC(), a.LC()) if j % 2 else (a.LC(), p.LC())
    u = int(num)*pow(int(den), -1, 7) % 7
    peeled.append(u)
    if j % 2:
        p -= u*a
    else:
        a -= u*Y*p
assert (a, p) == (one, zero) and tuple(reversed(peeled)) == w

tail = tuple(x*(2 if j % 2 else 4) % 7 for j, x in enumerate(w, 1))
print("tail:", tail)
for k in (41,42):
    L, R = [0]*(k+1), [0]*(k+1)
    seen = [set(), set()]
    residuals = 0
    for j, x in enumerate(w+tail):
        side = j % 2
        moving, fixed = (R,L) if side else (L,R)
        seen[side].add(tuple(moving))
        moving[0] = (moving[0]+x) % 7
        for i in range(2,k+1):
            rhs = R[0]*L[i-2] if i % 4 >= 2 else L[0]*R[i-2]
            moving[i] = (rhs-fixed[i]) % 7
            if i == 2 and not side:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == 0
        residuals += sum((L[i]+R[i]-(R[0]*L[i-2] if i%4 >= 2 else L[0]*R[i-2])) % 7 != 0
                         for i in range(2,k+1))
    counts = tuple(map(len,seen))
    print("k, distinct L/R, nonzero incidence residuals, final nonzero coordinates:",
          k, counts, residuals, sum(bool(x) for x in L+R))
    assert counts == (23,23) and residuals == 0 and not any(L+R)
```
