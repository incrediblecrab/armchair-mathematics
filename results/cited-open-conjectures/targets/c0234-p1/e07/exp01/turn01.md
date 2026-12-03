```python
from sympy import Poly, QQ, Rational, symbols, factorint
from functools import lru_cache

Y, z = symbols("Y z")
b = 2
h = b + 1
cz = Poly(1, z, domain=QQ)
Z = Poly(z, z, domain=QQ)
for j in range(1, 6):
    F = 1 + (1 + Z)*cz*(b*(1 + Z)**6 - h*cz)
    cz += Z**j * (F.nth(j) / (b + 2))
assert all((1 + (1 + Z)*cz*(b*(1 + Z)**6 - h*cz)).nth(j) == 0
           for j in range(6))
print("c coefficients, ascending in z:", [cz.nth(j) for j in range(6)])

T = Poly(Y, Y, domain=QQ)
A = (1 - T)**6
c = Poly(cz.as_expr().subs(z, Y - 1), Y, domain=QQ)
P = b*T**6 - h*c                 # B/X
D = (1 + T*c*P).exquo(A)
assert A*D - T*c*P == 1
original = A, P, c, D

rev = []
for j in range(13, 0, -1):
    if j % 2:
        assert P.degree() == A.degree() == j//2
        u = P.LC()/A.LC()
        P, D = P - u*A, D - u*T*c
    else:
        assert A.degree() == P.degree() + 1 == j//2
        u = A.LC()/P.LC()
        A, c = A - u*T*P, c - u*D
    assert u != 0
    rev.append(u)
assert (A, P, c, D) == (1, 0, 0, 1)
w = rev[::-1]
for i, u in enumerate(w):
    if i % 2 == 0:
        P, D = P + u*A, D + u*T*c
    else:
        A, c = A + u*T*P, c + u*D
assert (A, P, c, D) == original
print("rational half:", tuple(w))

tail = [u/h if i % 2 == 0 else u*h for i, u in enumerate(w)]
word = w + tail
for k in (21, 22):
    L, R = [Rational(0)]*(k+1), [Rational(0)]*(k+1)
    seen = [set(), set()]
    for i, u in enumerate(word):
        a, fixed = (L, R) if i % 2 == 0 else (R, L)
        a[0] += u
        for j in range(2, k+1):
            rhs = R[0]*L[j-2] if j % 4 in (2, 3) else L[0]*R[j-2]
            a[j] = rhs - fixed[j]
            if j == 2 and i % 2 == 0:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == 0
        assert all(L[j]+R[j] == (R[0]*L[j-2] if j % 4 in (2,3) else L[0]*R[j-2])
                   for j in range(2,k+1))
        seen[i % 2].add(tuple(a))
    assert not any(L+R) and [len(s) for s in seen] == [13,13]
    print("equation (1):", k, "zero edge restored; 13 distinct vertices per part")

@lru_cache(None)
def prime_support(n):
    return set(factorint(n))
bad = set()
for u in word:
    num, den = u.as_numer_denom()
    bad.update(prime_support(abs(int(num))), prime_support(int(den)))
print("exceptional primes for the full reduced word:", sorted(bad))
print("half mod 11:", tuple(int(u.p)*pow(int(u.q), -1, 11) % 11 for u in w))
```
