```python
from pathlib import Path
import runpy
import sympy as sp

p = runpy.run_path(str(Path("/tmp/three_column_pieri_umf2m35_/pieri.py")))
p["check"]()
if p["run"](22):
    n, K, W = 12, 13, 384
    B = 1 << W
    table = p["generic"](n, K, W)
    q = sp.Symbol("q")
    for h, l, d in [((6,4,2), (7,4,1), 2), ((4,4,4), (6,4,2), 1)]:
        R = sum(z*(z+1)//2 for z in h)
        layers = p["splitrows"](table[h].get(l, 0), R, K, W)
        value, rem = divmod(p["specialize"](layers, d*W), (B-1)**n)
        assert rem == 0
        coeff = []
        while value:
            digit = (value + B//2) % B - B//2
            coeff.append(digit)
            value = (value-digit)//B
        if not coeff:
            print("benchmark zero", p["rows"](h), p["rows"](l), d)
            continue
        lo = next(i for i,a in enumerate(coeff) if a)
        poly = sp.Poly.from_list(coeff[lo:][::-1], q, domain=sp.ZZ)
        print("benchmark", dict(mu=p["rows"](h), lam=p["rows"](l), d=d,
              lowest=lo-d*R, highest=len(coeff)-1-d*R,
              sum=int(poly.eval(1)), factors=sp.factor_list(poly.as_expr())), flush=True)
```
