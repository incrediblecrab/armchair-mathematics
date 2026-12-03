```python
from math import comb
import sympy as s

N = s.symbols("N")
def poly(f):
    return s.Poly(f, N, domain=s.QQ)

zero, one = poly(0), poly(1)
D, P = 10, 5

# F[m](n) = sum_{h=1}^{n-1} h^m, including F[0](n) = n-1.
F = [poly((s.bernoulli(m+1, N) - s.bernoulli(m+1, 1))/(m+1))
     for m in range(D+1)]
powers = [poly(N**i) for i in range(P+1)]
S = {}
for k in range(1, D+1):
    for p in range(min(P, k)+1):
        S[k, p] = comb(k, p) * sum(
            ((-1)**v * comb(p, v) * powers[p-v] * F[k-p+v]
             for v in range(p+1)), zero)

# z U' = U (z (log U)'); E[d,p] = [z^d t^p] U_N.
E = {(0, 0): one}
for d in range(1, D+1):
    for p in range(min(P, d)+1):
        total = sum(((-1)**(k-1) * S[k, q] * E[d-k, p-q]
                     for k in range(1, d+1)
                     for q in range(max(0, p-d+k), min(k, p)+1)), zero)
        E[d, p] = total.mul_ground(s.Rational(1, d))

def term(i, j):
    return sum((f.shift(i) * E[D-d, P-p].shift(j)
                for (d, p), f in E.items() if (D-d, P-p) in E), zero)

A, B = term(0, 2), term(1, 1)
C = A-B
print("degree and leading coefficient: A, B, C =",
      [(f.degree(), f.LC()) for f in (A, B, C)])
print("leading constant in N^2*C/(A+B) =", C.LC()/(A+B).LC())
print("C(N) factored =", s.factor(C.as_expr()))

# Independent check from the defining product, with P_0 = 1.
def direct(n):
    v = {(0, 0): 1}
    for h in range(1, n):
        w = v.copy()
        for (d, p), c in v.items():
            if d < D:
                w[d+1, p] = w.get((d+1, p), 0) + h*c
                if p < P:
                    w[d+1, p+1] = w.get((d+1, p+1), 0) + (n-h)*c
        v = w
    return v

def product_coeff(v, w):
    return sum(c*w.get((D-d, P-p), 0) for (d, p), c in v.items())

for n in [*range(9), 13, 30]:
    u, v, w = (direct(n+i) for i in range(3))
    assert (A.eval(n), B.eval(n)) == (product_coeff(u, w), product_coeff(v, v))
    if n in (4, 5, 6):
        print("N, A, B, C =", n, A.eval(n), B.eval(n), C.eval(n))

roots = C.intervals(eps=s.Rational(1, 100))
print("isolating intervals and multiplicities =", roots)
cut = max([0] + [int(s.floor(b))+1 for ((a, b), m) in roots])
print("integer sign checks through last root =", [(n, C.eval(n)) for n in range(cut+1)])
print("sign above last root =", s.sign(C.LC()))

# Alternative sign certificate on the whole ray N >= 5.
fall = poly(s.prod(N-i for i in range(5)))
Q, rem = C.div(fall)
if rem.is_zero:
    den, prim = Q.shift(5).clear_denoms(convert=True)
    content, prim = prim.primitive()
    print("C(N) / (N falling 5) in powers of N-5: scale =", content/den,
          "coefficients (ascending) =", prim.all_coeffs()[::-1])
```
