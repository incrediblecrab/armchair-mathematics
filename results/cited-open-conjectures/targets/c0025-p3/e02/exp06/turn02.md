```python
from fractions import Fraction as F
from collections import Counter
from itertools import accumulate
from math import comb, prod
import sympy as sp

N = 23
dims = (5, 7, 11, 13, 17, 19, 23)

def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

types = [[] for _ in range(N+1)]
for n in range(N+1):
    for p in partitions(n, n):
        m = tuple(Counter(p).values())
        e = sum((2*j+1)*v for j,v in enumerate(p)) - sum(v*(v+1)//2 for v in m)
        types[n].append((e, m, 1 not in p))

for q in (2, 4, 8, 16, 32):
    s = q+1
    t = [1] + list(accumulate((q**i-(-1)**i for i in range(1,N+1)), int.__mul__))
    B, C = [], []
    for n, items in enumerate(types):
        A = F(q**(n*(n-1)//2), t[n])
        weights = [(F(1, q**e * prod(t[j] for j in m)), ok) for e,m,ok in items]
        assert sum(w for w,_ in weights) == A
        B.append(sum(w for w,ok in weights if ok))
        C.append((-1)**n * F(-1,q)**(n*(n-1)//2) * A)
    R = [sum(B[j]*C[n-j] for j in range(n+1)) for n in range(N+1)]
    P = [F(1)]
    for n in range(1,N+1):
        P.append(sum(((s+1)*j-n)*R[j]*P[n-j] for j in range(1,n+1))/n)
    delta = list(accumulate(P))
    assert delta[3] == F(q**3-q,3*(q**3+1)) + F(1,q*q)
    if q == 2:
        assert delta[7] == F(307692397,697466880)
    low,dmin = min((delta[d],d) for d in dims if s%d)
    # Weighted absolute coefficient norm at r bounds the sum past degree N.
    r = F(3,2)
    x = r/q
    B_norm = 1 + x*x/(1-x)          # B_1=0 and B_n <= A_n <= q^-n.
    C_norm = 1 + x/(1-x/q)          # n(n-1)/2 >= n-1 for n>=1.
    tail = (B_norm*C_norm)**s / r**(N+1)
    assert low > F(11,30) and delta[N] > F(11,30) and tail < F(1,30)
    print("q, minimizing d<=23, floor(1000*min), floor(1000*delta23), ceil(1000*tail):",
          q, dmin, (1000*low).__floor__(), (1000*delta[N]).__floor__(), (1000*tail).__ceil__())

# Bonferroni over the s norm-one eigenvalues for d>=5 and q>=64.
# For k distinct ones, the intersection probability is at most s^-k,
# and at least s^-k*(1-k*q/(q^2-1)) by marking unique orthogonal eigenlines.
q = 64
s = q+1
b = F(q,q*q-1)
L = sum(F(comb(s,k),s**k)*(1-k*b) for k in (2,4)) - F(1,6) - F(1,120)
print("uniform d>=5, q>=64 lower bound, excess over 1/3:", L, L-F(1,3))
assert L > F(1,3)

# Independently extract the degree-three coefficient symbolically.
Q = sp.symbols("q", positive=True)
a, b = [], []
for n in range(4):
    weights = [(1/(Q**e * prod(prod(Q**i-(-1)**i for i in range(1,j+1)) for j in m)), ok)
               for e,m,ok in types[n]]
    a.append(sp.factor(sum(w for w,_ in weights)))
    b.append(sp.factor(sum(w for w,ok in weights if ok)))
R = []
for n in range(4):
    R.append(sp.factor(b[n]-sum(a[j]*R[n-j] for j in range(1,n+1))))
P = [sp.Integer(1)]
for n in range(1,4):
    P.append(sp.factor(sum(((Q+2)*j-n)*R[j]*P[n-j] for j in range(1,n+1))/n))
v = sp.factor(sum(P))
assert sp.factor(v - (Q**3-Q)/(3*(Q**3+1)) - 1/Q**2) == 0
print("d=3 exact delta; excess over 1/3:", v, sp.factor(v-sp.Rational(1,3)))
```
