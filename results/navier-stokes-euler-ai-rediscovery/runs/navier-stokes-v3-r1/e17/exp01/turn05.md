```python
import sympy as s

x, y, z, t = s.symbols("x y z t", real=True)
n, A, nu = s.symbols("n A nu", positive=True)
a = s.Function("a")(x)
h = s.Function("h")(y**2 + z**2)
b = s.Matrix([0, -z*h, y*h])
X = (x, y, z)
w = A*s.exp(-t)*a*s.cos(n*x)*b
d = s.Matrix([0, -y*h**2, -z*h**2])

def simp(v):
    return v.applyfunc(lambda e: s.trigsimp(s.simplify(e)))

assert s.simplify(sum(w[i].diff(X[i]) for i in range(3))) == 0
assert simp(b.jacobian(X)*b - d) == s.zeros(3, 1)
low = A**2*s.exp(-2*t)*a**2*d/2
high = low*s.cos(2*n*x)
lap = sum((w.diff(q, 2) for q in X), s.zeros(3, 1))
f = w.diff(t) - nu*lap + low
assert simp(f - w.jacobian(X)*w - (w.diff(t) - nu*lap) + high) == s.zeros(3, 1)

# Once supp Fourier(a) ⊂ [-1,1], all nonconstant harmonics
# of |cos(nx)|^5 pair to zero with a^5 for 2n > 5.
u = s.symbols("u", real=True)
mean5 = 2/s.pi*s.integrate(s.cos(u)**5, (u, 0, s.pi/2))
mean2 = s.integrate(s.cos(u)**2, (u, 0, s.pi))/s.pi
trial_mass = mean5*s.integrate(s.exp(-5*t), (t, 0, s.oo))
tail_mass = mean2*s.integrate(s.exp(-4*t), (t, 0, s.oo))/4
slab_mass = s.Rational(17, 16)**5
assert 1 < slab_mass < 2
print("W^5 / (A^5 ||a||_5^5 ||b||_5^5) =", trial_mass)
print("||high||_2^2 / (A^4 ||a^2||_2^2 ||d||_2^2) =", tail_mass)
print("normalized slab mass =", slab_mass, "; ceiling =", s.ceiling(slab_mass))
```
