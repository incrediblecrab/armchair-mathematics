```python
from collections import Counter
from itertools import product, combinations
from math import comb, gcd
import json, tempfile
from pathlib import Path
import sympy as s

x, t = s.symbols("x t")
work = Path(tempfile.mkdtemp(prefix="nicol-recip-"))
rows = []
stats = Counter()

def inside_two(f):
    # Schur recursion on f(2x), coefficients in ascending order.
    p = [a << i for i, a in enumerate(f)]
    while len(p) > 1:
        a, b = p[-1], p[0]
        if a <= abs(b):
            return False
        p = [a*p[i] - b*p[-1-i] for i in range(1, len(p))]
        h = gcd(*p)
        p = [v//h for v in p]
    return True

for d, a in product(range(1, 4), (1, 2)):
    bounds = [(a*comb(d,k)*5**k - 1)//2**k for k in range(1, d+1)]
    for tail in product(*(range(-b,b+1) for b in bounds)):
        g = (a,) + tail
        if gcd(*g) != 1:
            continue
        # The lift has positive values at +/-1 if it has no real roots.
        if any(u**d * sum(c*(2*u)**(d-i) for i,c in enumerate(g)) <= 0
               for u in (-1,1)):
            continue
        f = [0]*(2*d+1)
        for i,c in enumerate(reversed(g)):
            for k in range(i+1):
                f[d-i+2*k] += c*comb(i,k)
        if not inside_two(f):
            continue
        G = s.Poly.from_list(g, t, domain=s.ZZ)
        if G.count_roots(-s.oo,-2) or G.count_roots(2,s.oo):
            continue
        F = s.Poly.from_list(f[::-1], x, domain=s.ZZ)
        if not F.is_irreducible or (a == 1 and F.is_cyclotomic):
            continue
        u = int(G.count_roots(-2,2))
        rows.append((g,f,u))
        stats[d,a,u] += 1

(work/"traces.json").write_text(json.dumps(rows))
print("work:", work)
print("(trace degree, leading coefficient, unit conjugate pairs): count")
print(sorted(stats.items()), "total", len(rows))

# Exhaust the exceptional mirror indices independently of the size of R_n.
odd = sorted({int(k) for e in range(1,7) for k in s.divisors(2**e-1) if k>1})
print("exceptional odd indices:", odd)
for n in odd:
    S = s.Poly(s.cyclotomic_poly(n,x)+s.cyclotomic_poly(2*n,x),x)
    c, fs = S.factor_list()
    residual = [(F,e) for F,e in fs if not F.is_cyclotomic]
    assert S == s.Poly(c,x)*s.prod(F**e for F,e in fs)
    small = [(F,e) for F,e in residual if F.degree() in (2,4,6)
             and F.all_coeffs() == F.all_coeffs()[::-1]]
    print("mirror",n,2*n,"content",c,"residual degrees/multiplicities",
          [(F.degree(),e) for F,e in residual], "small",small)
    if small and sum(e for F,e in residual)>=2:
        print("COUNTEREXAMPLE:",n,2*n,c,[(F.as_expr(),e) for F,e in fs])
```
