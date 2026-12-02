```python
from functools import cache
import sympy as sp

q, n = sp.symbols("q n")
P = lambda e: sp.Poly(e, q, n, domain=sp.ZZ)
one, zero, Q, N = map(P, (1, 0, q, n))

@cache
def gaussian(j, i):
    if i < 0 or i > j:
        return zero
    if i == 0 or i == j:
        return one
    return gaussian(j-1, i-1) + Q**i * gaussian(j-1, i)

@cache
def flags(kind, j, mask):
    if not mask:
        return one
    r = mask.bit_length()
    rest = mask ^ (1 << (r-1))
    i = r-1
    total = zero
    if 0 <= i <= j:
        count = gaussian(j, i) * Q**(j-i)
        total += (N if kind == "B" else one) * count * flags("A", i, rest)
    i = r-2
    if kind == "B" and 0 <= i < j:
        total += gaussian(j, i) * Q**(2*(j-i)) * flags("B", i, rest)
    return total

beta = [flags("B", 4, m) for m in range(32)]
for i in range(5):
    for m in range(32):
        if m & (1 << i):
            beta[m] -= beta[m ^ (1 << i)]
abc = [sum((beta[31 ^ s] for s in range(16)
            if not (s & (s << 1)) and s.bit_count() == k), zero)
       for k in range(3)]
assert all(f.degree(n) <= 1 for f in abc)
for label, f in zip("abc", abc):
    print(label, "at n=2:", sp.factor(f.eval(n, 2).as_expr()),
          "; slope:", sp.factor(f.diff(n).eval(n, 2).as_expr()))

a, b, c = abc
D = b*b - 4*a*c
K = D.eval(n, 2)
L = D.diff(n).eval(n, 2)
J = D.diff(n).diff(n).eval(n, 2).exquo_ground(2)
# D = K + L*(n-2) + J*(n-2)^2.
for label, f in zip(("K", "L", "J"), (K, L, J)):
    coeff = f.shift(2).all_coeffs()
    print(label, "degree, min shifted coeff, constant, leading:",
          f.degree(), min(coeff), coeff[-1], coeff[0])
    print("factorization:", sp.factor(f.as_expr()))

def minimum(p):
    k, l, j = (int(f.eval(p)) for f in (K, L, J))
    choices = {0, p-2}
    if j > 0 and 0 < -l < 2*j*(p-2):
        t = (-l)//(2*j)
        choices.update((t, t+1))
    return min((k+l*t+j*t*t, t+2) for t in choices)

if all(min(f.shift(2).all_coeffs()) >= 0 for f in (K, L, J)) and K.eval(2) > 0:
    print("Uniform certificate: D >= K > 0; minimum attained at n=2 for every q>=2.")
    primes = [2, 3, 5, 7, 101]
else:
    primes = list(sp.primerange(2, 10001))
    print("Finite scan through prime", primes[-1])
for p in primes:
    d, m = minimum(p)
    if p <= 7 or p == primes[-1] or d < 0:
        vals = [int(f.eval(n, m).eval(p)) for f in abc]
        print("q, minimizing n, gamma, D:", p, m, vals, d)
    if d < 0:
        x = sp.Symbol("x")
        print("H* =", sp.expand(sum(v*x**i*(1+x)**(5-2*i)
                                    for i, v in enumerate(vals))))
        break
```
