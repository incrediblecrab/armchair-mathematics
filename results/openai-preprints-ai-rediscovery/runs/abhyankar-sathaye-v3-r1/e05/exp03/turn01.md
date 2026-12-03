```python
import sympy as s

x, y, z, u = s.symbols("x y z u")
X = (x, y, z)
h = (x-y)**2
F = z-h
H = (h, h, 1)
T = tuple(v-u*a for v, a in zip(X, H))

def pull(f, T):
    return s.expand(s.sympify(f).subs(dict(zip(X, T)), simultaneous=True))

def rank(fs):
    ps = [s.Poly(f, *X) for f in fs]
    mons = sorted(set().union(*(p.monoms() for p in ps)))
    return s.Matrix([[p.coeff_monomial(m) for m in mons] for p in ps]).rank()

W = [1, x, y, z]
for k in range(2):
    new = W.copy()
    for f in W:
        for a in s.Poly(pull(f, T), u).all_coeffs():
            if rank(new+[a]) > len(new):
                new.append(a)
    print("closure step", k+1, "dimension", len(new), "adjoined", new[len(W):])
    W = new

assert len(W) == 5
assert pull(F, T) == s.expand(F-u)
Tinv = tuple(v+u*a for v, a in zip(X, H))
assert all(pull(f, Tinv) == v and pull(g, T) == v for f, g, v in zip(T, Tinv, X))
rho = tuple(s.expand(f.subs(u, F)) for f in T)
assert pull(F, rho) == 0 and all(pull(f, rho) == f for f in rho)
print("F(T_u)-F =", s.expand(pull(F, T)-F), "; inverse T_{-u}; T_F is a retraction")
```
