```python
from itertools import permutations
from functools import cache
from math import prod
from sympy import ZZ, symbols, cyclotomic_poly
from sympy.polys.rings import ring

R, q = ring("q", ZZ)
x = symbols("q")

@cache
def br(h):
    assert h >= 1
    return sum((q**i for i in range(h)), R.zero)

def factors(p):
    if not p:
        return "0"
    val = min(e[0] for e in p)
    p = p.exquo(q**val)
    cyc = []
    for j in range(1, 100):
        f = R.from_expr(cyclotomic_poly(j, x))
        count = 0
        while p and not p.rem(f):
            p = p.exquo(f)
            count += 1
        if count:
            cyc.append((j, count))
    return (val, cyc, str(p))

def test(a):
    A, B = 2*a + 3, a - 1
    r = (a+5, a+4, a+3)
    fixed = br(A-B+1)*br(B+1)*br(A+3)
    perms = []
    common = R.one
    for b in permutations((0, 1, 4)):
        sign = (-1)**sum(b[i] > b[j] for i in range(3) for j in range(i+1, 3))
        g = tuple(r[i]-5+b[i] for i in range(3))
        # P_(A,B,0) -> P_(u,v) -> x_1^g[0], by Macdonald branching at t=q^2.
        terms = []
        for v in range(B+1):
            u = g[0]+g[1]-v
            if not (A >= u >= B and u >= g[0] >= v):
                continue
            num = prod(br(z) for z in (A-u+1, u-B+1, B-v+1, v+1,
                                       A-v+3, u+3, u-g[0]+1, g[0]-v+1))
            den = br(u-v+3)*br(u-v+1)
            common = common.lcm(den)
            terms.append((num, den))
        perms.append((b, sign, terms))

    total = R.zero
    d0 = R.zero
    for b, sign, terms in perms:
        K = sum((num*common.exquo(den) for num, den in terms), R.zero)
        d0 += sign*K
        total -= sign*K*sum((q**(r[i]-b[i]) for i in range(3)), R.zero)
    assert d0 == 0
    den = common*fixed
    g = total.gcd(den)
    num, den = total.exquo(g), den.exquo(g)
    if den.get((0,), 0) < 0:
        num, den = -num, -den
    print("a =", a, "D0 = 0; D1 numerator, denominator (q-valuation, cyclotomic factors, residual):",
          factors(num), factors(den), flush=True)
    # Finite three-variable norm is CT(P_rho(X)P_rho(X^-1)Delta)/3!.
    nn, nd = br(a+7)*br(a+2)*br(2*a+8), br(a+5)*br(a)*br(2*a+6)
    g = nn.gcd(nd)
    print("N_rho numerator, denominator:", factors(nn.exquo(g)), factors(nd.exquo(g)), flush=True)

for a in (2, 3, 4, 5, 6):
    test(a)
```
