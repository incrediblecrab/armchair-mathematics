```python
import sympy as s

# Transfer certificate for every routing depth d, not just d <= 12.
# T[h][j] counts a tail conditional on incoming color h, at excess j
# above one unit of weight per matched pair. Excess <= 2 needs colors <= 3.
pairs = [(a, b, a+b-1) for a in range(4) for b in range(4)
         if a != b and a+b <= 3]
def prepend(bit, T):
    return [[sum(T[b if bit else a][j-e] for a, b, e in pairs
                 if a != h and e <= j) for j in range(3)] for h in range(4)]

def features(T):
    u, v, w = [T[h][1] for h in range(3)]
    return s.Matrix([1, u, v, w, u*u + v*v, T[0][2] + T[1][2]])

a = s.symbols('a:4')
b = s.symbols('b:4')
T = list(zip((1, 1, 2, 2), a, b))
T0, T1 = prepend(0, T), prepend(1, T)
assert [row[0] for row in T0] == [row[0] for row in T1] == [1, 1, 2, 2]

# K propagates the signed (even minus odd) sum of features over all words.
K = s.Matrix([
    [ 0,  0,  0, 0, 0, 0],
    [ 1, -1,  1, 0, 0, 0],
    [ 0,  1, -1, 0, 0, 0],
    [-1,  0,  0, 0, 0, 0],
    [ 3,  4, -2, 0, 0, 0],
    [ 2, -1,  0, 1, 0, 0],
])
assert (features(T0)-features(T1)-K*features(T)).applyfunc(s.expand) == s.zeros(6,1)
# Consequently the unsigned sum of a_0-a_1 over all length-d words is -3k,
# where k=2^(d-1) is the number of arms on one spider.
assert s.expand(sum(U[0][1]-U[1][1] for U in (T0,T1))) == -3

tip = [[sum(a != h and e == j for a,b,e in pairs) for j in range(3)]
       for h in range(4)]
v3 = K**3 * features(tip)
assert list(v3) == [0, 6, -6, 0, -18, 3] and K*v3 == -2*v3
print("signed feature vector at d=3:", list(v3), "; eigenvalue -2 thereafter")

k, E = s.symbols('k E')
# For d>=3 the signed feature vector is (0,E,-E,0,-3E,E/2),
# E=6*(-2)^(d-3). For h=0,1 each arm has constant term 1:
# [x^2]prod = sum b + ((sum a)^2 - sum a^2)/2.
# For h=2 the constant term is 2 and its signed first-moment difference vanishes.
signed_Q, signed_B = -3*E, E/2
matched = s.factor(signed_B + (E*(-3*k) - signed_Q)/2 + E)
assert s.expand(matched - E*(3-3*k/2)) == 0
print("M=k*(d+1); bare difference at M+1 = E; matched difference at M+3 =", matched)
for d in (3, 4, 5, 12, 20):
    n_arms = 2**(d-1)
    e = 6*(-2)**(d-3)
    print("d", d, "k", n_arms, "bare", e,
          "matched", matched.subs({k:n_arms, E:e}))
```
