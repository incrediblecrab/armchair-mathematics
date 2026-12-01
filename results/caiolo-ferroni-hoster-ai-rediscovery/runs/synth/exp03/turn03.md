```python
import sympy as s

b, n, u, v = s.symbols("b n u v")
monomials = (b*n**2, n**2, b*n, n, b, 1)
tables = {
    "square, row 0": (
        (1021875,-1021875,0,5109375,0,0),
        (8275910,-3474360,-16884125,24160550,1356750,273425),
        (5973470,-15500,-21619030,4678550,917770,203420)),
    "square, rows 1 and 2": (
        (1021875,-1021875,0,5109375,0,0),
        (8275910,-3474360,-16884125,24159300,1358000,273425),
        (5973470,-15500,-21619030,4675500,920820,203420)),
    "split polar": (
        (27625000,-27625000,533203125,138125000,0,2666015625),
        (311592755,-152487755,3960301250,966538775,40820000,7177305025),
        (284120000,-2255245,1990671675,338525500,65449855,2495273405)),
    "nonsplit polar": (
        (25125000,-25125000,484375000,125625000,0,2421875000),
        (286226196,-140576196,3637126750,889861605,37396125,6635927880),
        (262545000,-2171304,1853038250,316635125,61155721,2322844520))
}
for name, table in tables.items():
    g = [sum(i*j for i,j in zip(c, monomials)) for c in table]
    delta = s.Poly(g[1]**2-4*g[0]*g[2], b, n).as_expr()
    step = s.Poly((delta.subs(b,b+1)-delta).subs({b:2+u,n:5+v}),u,v)
    lower = s.Poly(delta.subs({b:2,n:5+v}),v)
    assert min(step.coeffs()) > 0 and step.coeff_monomial(1) > 0
    assert min(lower.all_coeffs()) > 0
    assert all(min(s.Poly(z.subs({b:2+u,n:5+v}),u,v).coeffs()) > 0 for z in g)
    print(name)
    print("  smallest nonzero coefficient in D(b+1,n)-D(b,n), shifted:", min(step.coeffs()))
    print("  exact min over b: D(2,5+v), coefficients from constant up:",lower.all_coeffs()[::-1])
    print("  gamma at global minimum (2,5):",tuple(z.subs({b:2,n:5}) for z in g))
```
