```python
import sympy as s
from fractions import Fraction as F

q, M, x = s.symbols("q M x", nonzero=True)  # M=q^(2d), x=(-q)^(-i)
def lam(y): return (M*y - 1)/(q + 1)
def f(y): return (1-y)*(1+y-q*(q-1)/M)
def u(y): return 1 - M**2*f(y)/((M-1)*(M-q**2))

k, theta = lam(1), lam(q**-2)
b = (M-x**-2)/(q+1)
c = (x**-2-x**-1)/(q*(q+1))
b1 = k-(q-2)-1
checks = {
    "u0": u(1)-1,
    "u1": u(-1/q)-theta/k,
    "rank-two duality": u(x)-(lam(x)**2-(q-2)*lam(x)-k)/(k*b1),
    "full layer recurrence (7)": c*u(-q*x)+(k-b-c)*u(x)+b*u(-x/q)-theta*u(x),
}
for name, residual in checks.items():
    result = s.factor(residual)
    print(name, "residual:", result)
    assert result == 0

def end(y): return f(y).subs(M, x**-2)  # now x=(-q)^(-d)
drop = end(x)-end(-q*x)
z = (q**2-1)*x**2/((1-x)*(1-(q-1)*x))
R = q**2*(1-x)/(1+q*x)
assert s.factor(drop/end(x)-z) == 0
assert s.factor((end(-q*x)-end(q**2*x))/drop-R) == 0
print("exact z =", z, "; exact R =", R)

graphs = comparisons = 0
for Q in (2, 3, 4, 5, 7, 8, 9, 16, 25, 27):
    for d in range(2, 41):
        N = Q**(2*d)
        eig = [(((-1)**j)*Q**(2*d-j)-1)//(Q+1) for j in range(d+1)]
        K, t = eig[0], eig[2]
        assert sorted(eig, reverse=True)[1] == t
        U = [F(1), F(t, K)]
        for i in range(1, d):
            B = (N-Q**(2*i))//(Q+1)
            C = Q**(i-1)*(Q**i-(-1)**i)//(Q+1)
            U.append(((t-K+B+C)*U[-1]-C*U[-2])/B)
        T = [i*i*(1-U[1])/(1-U[i]) for i in range(1, d+1)]
        for i in range(1, d):
            assert (1-U[i+1])/(i+1) < (1-U[i])/i
            assert T[i] > T[i-1]
            comparisons += 1
        graphs += 1
        if (Q, d) == (2, 5):
            print("q=2,d=5: theta1 =", t, "; eligible T =", *T[2:])
print("graphs:", graphs, "; strict adjacent comparisons:", comparisons)
```
