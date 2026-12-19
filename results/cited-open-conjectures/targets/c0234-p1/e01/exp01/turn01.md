```python
from itertools import combinations
from math import prod
from sympy import GF, QQ, Poly, expand, symbols
from sympy.polys.fields import field
from sympy.polys.agca.extensions import MonogenicFiniteExtension

def matching_sums(z):
    return tuple(sum((prod((z[i] for i in I), start=z[0])
                      for I in combinations(range(7), j)
                      if all((i + 1) % 7 not in I for i in I)), z[0] - z[0])
                 for j in (1, 2, 3))  # z[0] = 1

B, C, D, x, y = symbols("B C D x y")
T = 1 + B + C + D
M1, M2, M3 = matching_sums((1, B, C, D, 1, x, y))
reduction = (
    expand(M1 - (1 + T + x + y)),
    expand(M2 - (T*M1 + B*D + C - T**2)),
    expand(M3 - (C + (D-B)*x + (B*D+C+B)*(x+y))),
)
print("Matching-equation identity residuals:", reduction)
assert reduction == (0, 0, 0)

def verify(label, one, a, char2, concrete=False):
    zero = one - one
    if char2:
        z = (one, a, a, a+one, one, a**3, a**3+a+one)
    else:
        two = one + one
        B, D, h = a+one, (a+two)/a, two-a**2
        z = (one, B, -B*D, D, one, two*B**2/h, -(a+two)**2/h)
    assert all(v != zero for v in z)
    M = matching_sums(z)
    assert M == (zero,)*3

    w = [one]
    for v in z[:-1]:
        w.append(one/(v*w[-1]))
    lam = z[-1]*w[-1]*w[0]
    alpha = w + [v/lam if i % 2 == 0 else lam*v for i, v in enumerate(w)]
    assert all(v != zero for v in alpha)

    # Reconstruct the walk from the zero edge using (24) and adjacency (1).
    L, R = [zero]*11, [zero]*11
    for u, v in zip(alpha[::2], alpha[1::2]):
        L = [L[0]+u] + [zero]*10
        for i in range(2, 11):
            rhs = R[0]*L[i-2] if i % 4 in (2, 3) else L[0]*R[i-2]
            L[i] = rhs - R[i]
            if i == 2:
                L[1] = L[2]
        R = [R[0]+v] + [zero]*10
        for i in range(2, 11):
            rhs = R[0]*L[i-2] if i % 4 in (2, 3) else L[0]*R[i-2]
            R[i] = rhs - L[i]
    nz = [i for i, c in enumerate(L+R) if c != zero]
    print(label, "M =", tuple(map(str, M)), "nonzero final coordinates =", nz)
    assert not nz
    if concrete:
        print("  weights:", tuple(map(str, z)))
        print("  increments:", tuple(map(str, alpha)))

for domain, char2 in ((QQ, False), (GF(2), True)):
    K, a = field("a", domain)
    verify(str(K), K.one, a, char2)

F5 = GF(5)
verify("F5, b=1", F5.one, F5.one, False, True)
a = symbols("a")
F4 = MonogenicFiniteExtension(Poly(a**2+a+1, a, modulus=2))
verify("F4, a^2+a+1=0, t=a", F4.one, F4.generator, True, True)
```
