```python
from itertools import combinations
from math import comb
from collections import Counter
import sympy as S

s, u, x = S.symbols("s u x")

def C(z, k):
    return S.prod(z-i for i in range(k)) / S.factorial(k)

# In U(4,s), choose the largest flat, then choose nested subsets inside it.
def flag(J):
    if not J:
        return 1
    return C(s, J[-1]) * S.prod(comb(j, i) for i, j in zip(J, J[1:]))

def beta(J):
    return S.expand(sum((-1)**(len(J)-k) * flag(I)
                        for k in range(len(J)+1) for I in combinations(J, k)))

A = beta((1, 2, 3))
B = beta((2, 3)) + beta((1, 3)) + beta((1, 2))
C2 = beta((2,))
P = S.expand(B-A-C2)
assert all(S.expand(f-g) == 0 for f, g in zip(
    (A, B, C2, P),
    (C(s-1, 3), 4*C(s, 3)-2*s+3, C(s, 2)-1, 3*C(s, 3)-3*s+5)))

# Delta numerator for F(s)/binom(s,4) - F(s+1)/binom(s+1,4);
# the common denominator is (s+1)*binom(s,4).
for name, F in (("a", A), ("c", C2), ("b-a-c", P)):
    delta = S.factor((s+1)*F - (s-3)*F.subs(s, s+1))
    shifted = S.Poly(delta.subs(s, u+4), u)
    assert all(v >= 0 for v in shifted.all_coeffs()) and shifted.eval(0) > 0
    print(name, "block contribution:", S.factor(F),
          "decrease numerator at s=4+u:", shifted.as_expr())

# Independent check from Definitions 2.4, 2.8, 3.1 on a mixed-size example.
# The exceptional hyperplanes intersect in three points, so the blocks below
# partition the 4-subsets and define a rank-5 paving matroid.
E = frozenset(range(1, 9))
large = [frozenset(range(1, 7)), frozenset(range(4, 9))]
blocks = large + [T for t in combinations(sorted(E), 4)
                  if not any((T := frozenset(t)) <= H for H in large)]
assert all(sum(frozenset(t) <= H for H in blocks) == 1
           for t in combinations(sorted(E), 4))
flats = [frozenset(t) for k in range(4) for t in combinations(sorted(E), k)]
rank = list(map(len, flats)) + [4]*len(blocks) + [5]
flats += blocks + [E]

mu, h = {}, []
for j, T in enumerate(flats):
    mu[j, j] = 1
    if j == 0:
        h.append([1])
        continue
    lower = [i for i in range(j) if flats[i] < T]
    hj = [0]*rank[j]
    for i in lower:
        mid = [k for k in lower if flats[i] <= flats[k]]
        mu[i, j] = -sum(mu[i, k] for k in mid)
        d = rank[j]-rank[i]
        K = [0]*(d+1)
        for k in mid+[j]:
            K[rank[k]-rank[i]] += (-1)**d * mu[i, k]
        assert sum(K) == 0
        # The coefficient of x^m in K/(x-1) is -sum(K[:m+1]).
        for m in range(d):
            q = -sum(K[:m+1])
            for p, hp in enumerate(h[i]):
                hj[m+p] += hp*q
    h.append(hj)

a, b, c = [sum(F.subs(s, len(H)) for H in blocks)-F.subs(s, len(E))
           for F in (A, B, C2)]
direct = sum(v*x**k for k, v in enumerate(h[-1]))
assert S.expand(direct - (a*(1+x)**4+b*x*(1+x)**2+c*x**2)) == 0
print("hyperplane size counts:", sorted(Counter(map(len, blocks)).items()))
print("H* by incidence inversion:", direct)
print("(a,b,c):", (a,b,c), "G(-1):", a-b+c, "discriminant:", b*b-4*a*c)
```
