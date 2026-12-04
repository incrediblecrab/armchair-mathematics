```python
import sympy as S
x, y, A, B, C, D = S.symbols("x y A B C D", real=True)
Q = x**2/4 + y**2

# Particular inverse of the flat Laplacian with zero Cauchy data on y=0.
def lift(g):
    h = 0
    while g != 0:
        t = S.integrate(S.integrate(g, y), y)
        h += t
        g = -S.diff(t, x, 2).expand()
    return h.expand()

def harmonic(n, a, b):
    z = ((x + S.I*y)**n).expand()
    return a*S.re(z) + b*S.im(z)

# Mean over the normalized ellipse (x,y)=(2 cos(theta),sin(theta)).
def mean(g):
    result = 0
    for (i,j), v in S.Poly(g, x, y).terms():
        if i%2 == j%2 == 0:
            result += v * 2**i * S.factorial(i)*S.factorial(j) / (
                4**((i+j)//2)*S.factorial(i//2)*S.factorial(j//2)*S.factorial((i+j)//2))
    return S.expand(result)

# s0=1/2, M=1, mu=-5, b=1/2. Hessian diag(1/2,2), T=2*pi, k=2.
P3 = lift(-5*x - 2*x*S.diff(Q,x,2)) + harmonic(3,A,B)
P4 = lift(-2*x*S.diff(P3,x,2) - 25*Q) + harmonic(4,C,D)
weighted_difference = mean(4*x**2 + 4*x*P3) - 5
period = mean(3*P3**2 - 2*P4)
a = S.solve(weighted_difference,A)[0]
c = S.solve(period.subs(A,a),C)[0]
print("weighted difference and period residuals:", weighted_difference, period)
print("A =",a," C =",c," B,D free")
jet = (Q+P3+P4).subs({A:a,C:c}).expand()
defect = ((1+2*x)*S.diff(jet,x,2)+S.diff(jet,y,2)+25*jet-S.Rational(5,2)+5*x).expand()
assert all(i+j>=3 for (i,j),v in S.Poly(defect,x,y).terms())
assert S.simplify(period.subs({A:a,C:c})) == 0
assert S.simplify(weighted_difference.subs(A,a)) == 0
for n in range(2,8):
    even = mean(harmonic(2*n,1,0))
    odd = mean(x*harmonic(2*n-1,1,0))
    assert even == S.binomial(2*n,n)*S.Rational(3,4)**n
    assert odd == 2*S.binomial(2*n-1,n)*S.Rational(3,4)**(n-1)
    assert mean(harmonic(2*n,0,1)) == mean(x*harmonic(2*n-1,0,1)) == 0
    print("order", n, "even and weighted odd means", even, odd)
```
