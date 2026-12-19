```python
import sympy as sp

x, y, t, u = sp.symbols("x y t u", integer=True)
T, U, R, Y = sp.symbols("T U R Y", nonnegative=True, integer=True)

def equal(a, b):
    assert sp.expand(a-b) == 0, (a, b)

def nonnegative(expr, substitutions):
    poly = sp.Poly(sp.expand(sp.sympify(expr).subs(substitutions, simultaneous=True)),
                   T, U, R, Y)
    assert all(c >= 0 for c in poly.coeffs()), poly
    return sp.factor(poly.as_expr())

# Equation (23): a block is (part, multiplicity). Each drop contributes
# G(drop,width). A zero initial multiplicity gives width 0 and factor 1.
def koh(width, blocks):
    rows = cells = shift = 0
    factors = []
    for i, (part, count) in enumerate(blocks):
        rows += count
        cells += part*count
        shift += part*(part-1)*count
        drop = part - (blocks[i+1][0] if i+1 < len(blocks) else 0)
        factors.append((drop, sp.expand(rows*(width+2)-2*cells)))
    equal(2*shift + sum(r*s for r,s in factors), width*cells)
    return sp.expand(shift), factors

for p in (2, 3):
    d = x*y
    step = p*(p-1)
    loss = 2*(p-1)
    e = d-loss*t
    domain = {t:T, x:T+1+R, y:p+1+Y}  # 0 <= t < x, y >= p+1
    nonnegative(e-loss, domain)

    # Common tail: x successive one-part choices in G(p,d), versus
    # the single rectangular partition (p^x) in G(p*x,y).
    shift, [(r,w)] = koh(y, [(p,x)])
    equal(shift, step*x)
    equal(r, p)
    equal(w, d-loss*x)
    subshift, [(r,w)] = koh(e, [(p,1)])
    equal(subshift, step)
    equal(r, p)
    equal(w, e-loss)

    # Each iteration requires a singleton slope at step*t. Its matching
    # large-rectangle term starts at exactly that rank with coefficient 1.
    z, [(r,w)] = koh(e, [(1,p)])
    equal(z, 0)
    equal(r, 1)
    equal(w, p*e)
    h, factors = koh(y, [(p,t),(1,p*(x-t))])
    equal(h, step*t)
    for r,w in factors:
        nonnegative(w, domain)
    nonnegative(p*d-2*h, domain)
    print(f"a={p}: common tail q^({shift}) G({p},{sp.factor(d-loss*x)}); "
          f"singleton at k={h} certified for every 0 <= t < x.")

# The only other partition of 3 is (2,1). Its slope demand at step t
# is the interval from 6*t+2 through 6*t+2+(e-2), inclusive.
e = x*y-4*t
z, [(r1,w1),(r2,w2)] = koh(e, [(2,1),(1,1)])
equal(z, 2)
equal(r1, 1)
equal(r2, 1)
equal(w1, e-2)
equal(w2, 2*e-2)
equal(6*t+z+w1, x*y+2*t)

# For each u the last two q-integer factors give slope >=1 on [h,h+B].
# Prove all interval inequalities as polynomial identities or polynomials
# with nonnegative coefficients in nonnegative integer parameters.
v = 3*x-3*t-2*u
domain = {t:T, u:1+U, x:T+1+U+R, y:4+Y}  # 1 <= u <= x-t
h, [(r1,A),(r2,B),(r3,C)] = koh(y, [(3,t),(2,u),(1,v)])
assert (r1,r2,r3) == (1,1,1)
equal(h, 6*t+2*u)
for name, expr in [("v-1",v-1), ("A",A), ("B-2",B-2), ("C-B",C-B)]:
    print(name, "=", nonnegative(expr, domain))
equal(h.subs(u,1), 6*t+2)
equal(h.subs(u,u+1)-h, 2)
equal((h+B).subs(u,x-t), x*y+2*t)
nonnegative(3*x*y-2*(h+B), domain)
print("a=3: consecutive starts differ by 2, B>=2, and the final right "
      "endpoint is exactly xy+2t. The full demanded interval is covered, "
      "including both endpoints, with no area-parity restriction.")
```
