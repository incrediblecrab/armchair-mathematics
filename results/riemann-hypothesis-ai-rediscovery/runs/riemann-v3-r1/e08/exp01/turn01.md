```python
import sympy as sp

h = 4
N = 2**h
I = list(range(N, 2*N))
C = sp.Matrix([[sp.Rational(1, m*m + n*n - 1) for n in I] for m in I])
v = sp.Matrix([sp.mobius(n) for n in I])
b = (C*v)[:h, :]
A = C[:h, :h]
full = (v.T*C*v)[0]
compressed = (b.T*A.inv()*b)[0]

d = [sp.Integer(1)] * N
squares = 0
for t in I[:h]:
    signed_sum = sum(v[j]*d[j]/(t*t + n*n - 1) for j, n in enumerate(I))
    squares += (2*t*t - 1)*signed_sum**2
    d = [x*sp.Rational(n*n - t*t, n*n + t*t - 1) for x, n in zip(d, I)]

D = sp.diag(*d)
assert C - C[:, :h]*A.inv()*C[:h, :] == D*C*D
assert compressed == squares
err = full - compressed
assert 0 <= err <= sp.Rational(3, 5)**(2*h) <= sp.Rational(1, N)

# Print narrow exact enclosures without printing the full denominators.
for name, x in [('full', full), ('compressed', compressed), ('residual', err)]:
    assert x > 0
    e = 0
    while x * 10**e < 10**8:
        e += 1
    k = sp.floor(x * 10**e)
    print(f'{name}: {k}/10^{e} <= value < {k+1}/10^{e}')
print("Schur complement identity and signed-square decomposition: exact")
```
