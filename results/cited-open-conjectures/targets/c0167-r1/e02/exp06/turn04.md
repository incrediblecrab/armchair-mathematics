```python
import sympy as sp

k, h, b, z = sp.symbols("k h b z")
for kind, t in (("edge", 1), ("clique", 2), ("star", 2)):
    groups = [(2, 1), (1, 2)] if kind == "star" else [(t, t+1)]
    p = t+1 if kind == "star" else 2*t
    S = sum(r*c for r, c in groups)
    C = h*sum(c*r*(r-1) for r, c in groups)/p
    counts = {k: 1, k-1: k-1-h*(t+1)}
    for r, c in groups:
        a = k-1+r
        counts[a] = counts.get(a, 0) + h*c

    # B <= R by 1/sqrt(a*v) >= 2/(a+v). Count both sides.
    B = 1/k + C
    classes = list(counts.items())
    for i, (a, c) in enumerate(classes):
        B += c*(c-1)/a
        for v, m in classes[:i]:
            B += 4*c*m/(a+v)
    B += sum(4*h*c*r/(k-1+r+p) for r,c in groups)

    x = 2*h*S/(2*k+1)
    q = k+x
    P = (x*x+(k+1)*x+1)*(q-p)-2*h*S
    shift = {h: b+1, k: 1+(t+1)*(b+1)+z}
    for label, expr in (("q-p", q-p), ("P(q)", P), ("B-C-q", B-C-q)):
        n, d = sp.fraction(sp.cancel(expr))
        n, d = (sp.Poly(v.subs(shift, simultaneous=True), b, z) for v in (n, d))
        if d.TC() < 0:
            n, d = -n, -d
        pos = all(v.TC()>0 and min(v.coeffs())>0 for v in (n, d))
        print(kind, label, "positive-coefficient certificate:", pos,
              "constants:", n.TC(), d.TC(),
              "minima of nonzero coefficients:", min(n.coeffs()), min(d.coeffs()))

# For t>=3, reduce the sharp-gap root test to one variable. At fixed t,
# first minimize k to 1+h*(t+1). Then (q-p)/h and
# u^2+(k+1)*u+1 both increase in h, where u=C-g and q=k+u.
t = sp.symbols("t")
for kind in ("clique", "star"):
    c, g, p, S = (( (t*t-1)/2, sp.Rational(3,2), 2*t, t*(t+1))
                  if kind == "clique" else
                  (t*(t-1)/(t+1), sp.Rational(2,3), t+1, 2*t))
    u = c-g
    q = t+2+u  # h=1 and k=t+2
    P = (u*u+(t+3)*u+1)*(q-p)-2*S
    for label, expr in (("u", u), ("pole", q-p), ("P", P)):
        n, d = sp.fraction(sp.cancel(expr))
        n, d = (sp.Poly(v.subs(t,z+3),z) for v in (n,d))
        assert all(v.TC()>0 and min(v.all_coeffs())>=0 for v in (n,d))
        print(kind, "t>=3 base", label, "numerator, denominator in z=t-3:",
              n.all_coeffs(), d.all_coeffs())
```
