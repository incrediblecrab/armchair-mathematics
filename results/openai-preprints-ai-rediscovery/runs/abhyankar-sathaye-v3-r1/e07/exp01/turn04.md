```python
import sympy as s

x, y, z, t, u, v, c = s.symbols("x y z t u v c")
F = z - x*y
ambient, chart = (x, y, z), (t, u, v)
charts = [
    ("A", (F, x, F*y), (u, v/t, t + u*v/t), t),
    ("B", (F, (F-1)*x, y), (u/(t-1), v, t + u*v/(t-1)), t-1),
]

def compose(fs, variables, values):
    return tuple(s.cancel(f.xreplace(dict(zip(variables, values)))) for f in fs)

def fiber_relations(forward, a, domain):
    # Eliminate the three ambient variables from the graph on F=a.
    G = s.groebner([F-a, u-forward[1], v-forward[2]],
                   z, x, y, u, v, order="lex", domain=domain)
    return tuple(p.as_expr() for p in G.polys
                 if not (p.as_expr().free_symbols & {x, y, z}))

for name, forward, inverse, d in charts:
    assert compose(forward, ambient, inverse) == chart
    assert compose(inverse, chart, forward) == ambient
    numerators = tuple(s.cancel(d*f) for f in inverse)
    assert all(s.denom(f) == 1 for f in numerators)
    pulled = compose(numerators, chart, forward)
    assert all(s.expand(p - d.subs(t, F)*a) == 0 for p, a in zip(pulled, ambient))
    det = s.factor(s.Matrix(forward).jacobian(ambient).det())
    assert s.expand(det - d.subs(t, F)) == 0
    relations = [fiber_relations(forward, a, domain) for a, domain in
                 [(c, s.QQ.frac_field(c)), (0, s.QQ), (1, s.QQ)]]
    assert relations == ([(), (v,), ()] if name == "A" else [(), (), (u,)])
    print(name, "inverse numerators:", numerators, "Jacobian:", det,
          "fiber kernels (generic,0,1):", relations)

transition = compose(charts[1][1], ambient, charts[0][2])
assert transition == (t, s.expand((t-1)*u), v/t)
assert s.expand(t - (t-1)) == 1
repaired_A = (F, x, s.cancel(charts[0][1][2]/F))
repaired_B = (F, s.cancel(charts[1][1][1]/(F-1)), y)
assert repaired_A == repaired_B == (F, x, y)
assert s.Matrix(repaired_A).jacobian(ambient).det() == 1
print("overlap A→B:", transition, "common repaired chart:", repaired_A)
```
