```python
from itertools import combinations
from functools import cache
import sympy as S

q, n, L, K, x = S.symbols("q n L K x")
e = q**2 + 1
u = q**2 + q + 1
s = (q + 1)*e
v = q*(q + 1)
V = q*s + 1
alpha = v/q**3

@cache
def gaussian(a, b):
    if b < 0 or b > a:
        return 0
    if b == 0 or b == a:
        return 1
    return S.expand(gaussian(a-1, b-1) + q**b*gaussian(a-1, b))

def subsets(t):
    return [c for j in range(len(t)+1) for c in combinations(t, j)]

flags = {}
for t in subsets((1, 2, 3, 4)):
    # Fix the part of the flag at ranks 1 and 2. All higher flats survive.
    if 2 in t:
        count, prev = (K + L if 1 in t else L), 2
    elif 1 in t:
        count, prev = n, 1
    else:
        count, prev = 1, 0
    for j in t:
        if j > prev:
            count *= gaussian(5-prev, j-prev)
            prev = j
    flags[t] = count

def beta(t):
    return S.expand(sum((-1)**(len(t)-len(a))*flags[a] for a in subsets(t)))

A = beta((1, 2, 3, 4))
Y = beta((1, 3, 4))
B = beta((2, 3, 4)) + Y + beta((1, 2, 4))
C = beta((2, 4))

# Independently recover H from the defining incidence inverse.
# The twisted kernel is R^{-1}Sgn; Q=(xR-Sgn)/(x-1), so H=Q^{-1}R.
R = [(-x)**j for j in range(6)]
Q = [(-1)**j*sum(x**i for i in range(j+1)) for j in range(6)]
H = 0
for t, count in flags.items():
    weight, prev = (-1)**len(t)*count, 0
    for j in t:
        weight *= Q[j-prev]
        prev = j
    H += weight*(R[5-prev] - Q[5-prev])
assert S.expand(H - A*(1+x)**4 - B*x*(1+x)**2 - C*x**2) == 0

def check(a, b):
    assert S.cancel(a-b) == 0

check(Y, q**3*u*(n-e))
check(A, q**3*K-Y)
check(B, q**3*(L-e*u)+Y+v*(K+e)-q*u*n)
check(C, v*(L-e))

E = B-alpha*A-C/alpha
D = u*((q+1)*n-e*(2*q**2+2*q+1)/(q+1))
check(E, q**2*u*((q+1)*n-(2*q+1)*e))
check(E-alpha*A, v*(D-K))
pair = n*(n-1)/2
print("Class-wide certificate:")
for name, expr in [
    ("3V-2eu", 3*V-2*e*u),
    ("D(2e)-binom(2e,2)", (D-pair).subs(n, 2*e)),
    ("D(s)-s*q*e", (D-n*q*e).subs(n, s)),
    ("s*q*e-binom(s,2)", (n*q*e-pair).subs(n, s)),
    ("slope of D minus q*e", S.diff(D, n)-q*e),
]:
    print(name, "=", S.factor(expr))

# All primes >=19 are odd, so floor(V/2)=(V-1)/2.
N = (V-1)/2
lines = e*V-1
family = {n:N, L:lines, K:N*s-lines}
a, b, c = [S.Poly(h.subs(family), q) for h in (A, B, C)]
gap = b*b-8*a*c
print("Leading (degree, coefficient) of A,B,C:",
      [(p.degree(), p.LC()) for p in (a,b,c)])
print("Leading term of 1/2-J: coefficient, power of q:",
      gap.LC()/(2*b.LC()**2), gap.degree()-2*b.degree())

for p in (19, 53, 211):
    aa, bb, cc = (h.eval(p) for h in (a,b,c))
    jj = 4*aa*cc/bb**2
    print("q =", p, "J =", jj, "approx", jj.evalf(10))
    if p == 19:
        print("n,L,K =", [h.subs(q,p) for h in (N,lines,N*s-lines)])
        print("A,B,C =", (aa,bb,cc))
        print("B^2-8AC =", bb**2-8*aa*cc)
        print("B^2-4AC =", bb**2-4*aa*cc)
```
