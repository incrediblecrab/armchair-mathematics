```python
from math import exp, expm1, log
from scipy.integrate import quad
from scipy.special import exp1
from scipy.linalg import eigvalsh, toeplitz

beta = 3/4
L = log(6)
h = L/4
nodes = [(log(n), n**(-beta)/k) for n, k in [(2,1), (3,1), (4,2), (5,1)]]

# Lower bound using only |C(v)| <= C(0) and C(v)=0 for v >= L.
def worst(v):
    if v == 0:
        return beta
    if v <= log(2):
        return (expm1(-v) + expm1((1-beta)*v) - 2*expm1(-beta*v))/v
    return (exp(-v) - exp((1-beta)*v) + 2*exp(-beta*v))/v

arch = quad(worst, 0, L, points=[log(2)])[0] + exp1(L)
print("universal lower bound / C(0):", log(4) + arch - sum(w for _, w in nodes))
print("lower bound even dropping positive E1 tail:", log(4) + arch - exp1(L) - sum(w for _, w in nodes))

def b(t):
    x = abs(t)
    return 2/3-x*x+x**3/2 if x < 1 else max(2-x,0)**3/6

def entry(d):
    def c(v):
        return (b(v/h+d) + b(v/h-d))/2
    c0 = c(0)
    def integrand(v):
        A = exp((1-beta)*v) - 2*exp(-beta*v)
        S = expm1(-v) + expm1((1-beta)*v) - 2*expm1(-beta*v)
        return (S*c0 + A*(c(v)-c0))/v if v else beta*c0
    return (log(4)+exp1(L))*c0 + quad(integrand, 0, L, points=[j*h for j in (1,2,3)])[0] - sum(w*c(v) for v,w in nodes)

row = [entry(d) for d in range(3)]
print("form first row / h:", row)
print("eigenvalues relative to C(0):", eigvalsh(toeplitz(row), toeplitz([b(j) for j in range(3)])))
```
