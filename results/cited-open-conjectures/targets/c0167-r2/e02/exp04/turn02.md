```python
import sympy as s

k, a, h, ell, r, mu, x = s.symbols("k a h ell r mu x", integer=True)
u = k-a
Q = s.Matrix([[u, a, 0], [u, a, h], [0, a, 1+ell-r]])
P = x*(x-k)*(x-1-ell+r) - a*h*(x-u)
assert s.expand(Q.charpoly(x).as_expr().subs(Q.charpoly(x).gen, x) - P) == 0

# b,p,q are reciprocal square roots of the marked, auxiliary-port,
# and original-port degrees. All core-edge terms cancel.
b, p, q = s.symbols("b p q", positive=True)
def port_contribution(v):
    return h*(2*a*b*v + 1-a*v**2)
diff = s.factor(port_contribution(q)-port_contribution(p))
assert s.expand(diff - a*h*(p-q)*(p+q-2*b)) == 0
print("R(G)-2R(auxiliary half) =", diff)

# mu is ell-r rounded UP to even, so e=mu-(ell-r) is 0 or 1.
e = s.symbols("e", integer=True)
d1, dG, dH = k-1+h, a+ell+r, a+ell-r+e
slack = 2*((k-1-a)+(h-1-ell)) + (2-e)
assert s.expand(2*d1-dG-dH-slack) == 0
print("2*d1-dG-dH = 2*(k-1-a) + 2*(h-1-ell) + (2-e), at least 1")

# z=1/t, k=t^3, a=t. Compute the leading margin without subtracting
# two quantities of order t^3. Here c=ell+r and v=1+ell-r.
z, c, v, w = s.symbols("z c v w", positive=True)
f0 = 1/s.sqrt(1-z**3)
f1 = 1/s.sqrt(1+(h-1)*z**3)
f2 = 1/s.sqrt(1+c*z)
R_minus_k = h - (1-z**2)/z*(f0-f1)**2 - h*(z*f1-f2)**2
print("R-k near z=0:", s.series(R_minus_k, z, 0, 2))
scaled_P = w*(1+z**7*w)*(1-v*z**3+z**7*w)-h*(1+z**5*w)
subs = {k: z**-3, a: z**-1, x: z**-3+z**4*w, ell: v+r-1}
assert s.expand(z**2*P.subs(subs, simultaneous=True)-scaled_P) == 0
print("z^2 P(k+z^4*w) at z=0:", scaled_P.subs(z, 0))
```
