```python
from collections import Counter
from math import prod
from sympy import Poly, QQ, Rational, factor
from sympy.polys.fields import field

K, q = field("q", QQ)
x = q.as_expr()
one, zero = K.one, K.zero
N = 7

def partitions(n, top):
    if n == 0:
        yield ()
    for k in range(min(n, top), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def unitary_order(n, z):
    return z**(n*(n-1)//2) * prod(z**i - (-1)**i for i in range(1, n+1))

A, B = [zero]*(N+1), [zero]*(N+1)
for n in range(N+1):
    for p in partitions(n, n):
        cols = [sum(k >= j for k in p) for j in range(1, n+1)]
        js = [j for m in Counter(p).values() for j in range(1, m+1)]
        centralizer = q**(sum(c*c for c in cols) - sum(js)) * prod(
            q**j - (-1)**j for j in js
        )
        w = one / centralizer
        A[n] += w
        if 1 not in p:
            B[n] += w
    assert A[n] * unitary_order(n, q) == q**(n*(n-1))

# H=B/A and F=H^(q+1), using H F'=(q+1) H' F.
H, F = [one], [one]
for n in range(1, N+1):
    H.append(B[n] - sum(A[j]*H[n-j] for j in range(1, n+1)))
    F.append(sum(((q+2)*j-n)*H[j]*F[n-j] for j in range(1, n+1))/n)
delta = sum(F)  # [t^7] F/(1-t)
P = Poly(delta.numer.as_expr(), x, domain=QQ)
Q = Poly(delta.denom.as_expr(), x, domain=QQ)
if Q.LC() < 0:
    P, Q = -P, -Q

for v in (4, 8, 16, 32):
    d = P.eval(v)/Q.eval(v)
    order = unitary_order(N, v)//(v+1)
    D = d*order
    assert D.is_Integer
    print("q, degree, |PSU|, D, delta, 325D-89|PSU|:",
          v, v**6*(v**7+1)//(v+1), order, D, d, 325*D-89*order)

# Independent q=4 extraction by ordinary truncated products and division.
def mul(a, b):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N+1)]

a, b = ([c.as_expr().subs(x, 4) for c in seq] for seq in (A, B))
a5 = b5 = [1] + [0]*N
for _ in range(5):
    a5, b5 = mul(a5, a), mul(b5, b)
f = []
for n in range(N+1):
    f.append(b5[n] - sum(a5[j]*f[n-j] for j in range(1, n+1)))
assert sum(f) == P.eval(4)/Q.eval(4)

print("denominator:", factor(Q.as_expr()))
print("limit:", P.LC()/Q.LC() if P.degree() == Q.degree() else "unequal degrees")

def sign_certificate(label, poly):
    _, primitive = poly.clear_denoms(convert=True)[1].primitive()
    shifted = primitive.shift(4)
    cs = shifted.all_coeffs()
    print(label, "degree, negative/zero/positive coefficients at q=4+y:",
          shifted.degree(), (sum(1 for c in cs if c < 0), cs.count(0),
                             sum(1 for c in cs if c > 0)),
          "constant, leading, minimum:", shifted.TC(), shifted.LC(), min(cs))

sign_certificate("Q", Q)
sign_certificate("325P-89Q", 325*P-89*Q)
sign_certificate("P'Q-PQ'", P.diff()*Q-P*Q.diff())
```
