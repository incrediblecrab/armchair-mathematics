```python
from math import comb, factorial, prod
from collections import Counter
import sympy as S

q, t = S.symbols("q t")
s = q + 1
b = q/(q**2-1)
a = 1 - 1/(q*(q-1))
def w(k):
    return prod(s-i for i in range(k))/(factorial(k)*s**k)
def loss(k):
    return a*(k*(1-b)/s - comb(k,2)/s**2)

# Mark k orthogonal nonsingular eigenlines with distinct prescribed eigenvalues.
# Their expected count is s^-k. If the orthogonal complement has another
# nonsingular line of a marked eigenvalue, there are >=q(q-1) markings.
# In the complement, each such event has probability >=(1-b)/s by marking
# one line uniquely; each pair has probability <=s^-2. Here b bounds the
# probability of any eigenvector of a prescribed eigenvalue, singular or not.
L = S.factor(1 - w(1)*(1-loss(1)) + w(2)*(1-2*b)
             - w(3)*(1-loss(3)) + w(4)*(1-4*b) - w(5))
ex = S.factor(L-S.Rational(11,30))
print("Bonferroni bound minus 11/30:", ex)
for Q in [4,8,16,32,64,128]:
    print("q, exact excess:", Q, ex.subs(q,Q))
num, den = S.fraction(ex)
for Q in [4,8,16,32,64,128]:
    h, k = (S.Poly(v.subs(q,t+Q),t) for v in (num,den))
    if min(h.all_coeffs())>0 and min(k.all_coeffs())>0:
        print("positive shifted polynomials at",Q,"; numerator coefficients",h.all_coeffs())
        break
else:
    raise AssertionError("no positivity certificate")

def partitions(n, cap):
    if n == 0:
        yield ()
    for j in range(min(n,cap),0,-1):
        for rest in partitions(n-j,j):
            yield (j,)+rest

A, B, R, P = [], [], [], [S.Integer(1)]
for n in range(6):
    full = restricted = S.Integer(0)
    for p in partitions(n,n):
        m = Counter(p)
        e = sum((2*i+1)*v for i,v in enumerate(p)) - sum(v*(v+1)//2 for v in m.values())
        c = q**e*prod(prod(q**i-(-1)**i for i in range(1,v+1)) for v in m.values())
        full += 1/c
        if not m[1]:
            restricted += 1/c
    A.append(S.factor(full))
    B.append(S.factor(restricted))
    R.append(S.factor(B[n]-sum(A[j]*R[n-j] for j in range(1,n+1))))
    if n:
        P.append(S.factor(sum(((s+1)*j-n)*R[j]*P[n-j] for j in range(1,n+1))/n))
v = S.factor(sum(P))
assert v.subs(q,2)==S.Rational(5593,12672)
assert v.subs(q,4096)==S.Rational(137101066202906033575568566838496775284892069019647,
                                  373870499070778461937305347803175018999386440990720)
print("exact d=5 excess over 11/30:", S.factor(v-S.Rational(11,30)))
print("d=5 limit and first correction:", S.limit(v,q,S.oo),
      S.limit(q*(v-S.Rational(11,30)),q,S.oo))
```
