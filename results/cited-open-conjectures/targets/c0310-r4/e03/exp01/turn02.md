```python
import sympy as s
from functools import cache

# Check the local identities for a coefficientwise lower bound at arbitrary N,g.
y, z, a, b, x, g, m, j = s.symbols("y z a b x g m j")
L = y + z*b
outer = L*(L + (g+1)*b)
inner = (L+b)*(L+g*b)
print("boundary-pair slack:",
      s.factor((z+1)*(z+g)*outer - z*(z+g+1)*inner))

tau = lambda z: z*(z+g+1)/((z+1)*(z+g))
T = lambda j: (m-j)*(m+g)/(m*(m-j+g))
assert s.cancel(T(0)-1) == 0
assert s.cancel(T(j)/T(j-1)-tau(m-j)) == 0
print("product of the first j boundary ratios:", T(j))

# M_g(x) = product_{i=0}^{g-1}(x+i*a+(g-1-i)*b).
# For E_g = M_{g+1} - (x+g*(a+b))*M_g, the multiplier of
# M_{g-1}(x+b) after subtracting (x+g*a)*E_{g-1}(x+b) is:
central = ((x+g*a)*(x+b+(g-1)*(a+b))
           - (x+g*(a+b))*(x+(g-1)*a))
print("central induction remainder multiplier:", s.factor(central))
assert s.expand(central-g*a*b) == 0

@cache
def f(n):
    v = [1]
    for h in range(1, n+1):
        u = n+1-h
        v = [h*c + u*d for c,d in zip(v+[0], [0]+v)]
    return v

def mul(v,w):
    out = [0]*(len(v)+len(w)-1)
    for i,c in enumerate(v):
        for j,d in enumerate(w):
            out[i+j] += c*d
    return out

shapes = coefficients = 0
for N in range(65):
    m = N+1
    A = N//2+1
    for g in range(1,17):
        pos = mul(f(N), f(N+g+1))
        neg = mul(f(N+1), f(N+g))
        assert len(pos) == len(neg) == 2*N+g+2
        for k,(p,q) in enumerate(zip(pos,neg)):
            # Sharper split-factor bound, then its simpler uniform corollary.
            assert m*m*(A+g)*p >= (m+g)**2*A*q, (N,g,k)
            assert (m+g)**2*(p-q) >= g*g*p > 0, (N,g,k)
            if (N,g,k) == (9,1,3):
                print("N=9,g=1,k=3: p, q, d, uniform-bound slack:",
                      p, q, p-q, (m+g)**2*(p-q)-g*g*p)
        shapes += 1
        coefficients += len(pos)
print("both bounds verified:", shapes, "minors,", coefficients, "ordinary coefficients")
```
