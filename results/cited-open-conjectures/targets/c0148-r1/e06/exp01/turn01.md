```python
from functools import cache
from fractions import Fraction
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R, q = ring("q", ZZ)
one, zero = R.one, R.zero

@cache
def bracket(k):
    assert k > 0
    return sum((q**j for j in range(k)), zero)

def experiment(r):
    n, m = 2*r, r+1
    H = [one] + [zero]*n
    for j in range(m):
        for k in range(1, n+1):
            H[k] = H[k] + q**j * H[k-1]

    @cache
    def xy(a, i):
        return H[i]*H[a-i]

    def monomial(a, c, b):
        return sum((xy(a, i)*xy(c, b-i)
                    for i in range(max(0, b-c), min(a, b)+1)), zero)

    @cache
    def C(a, u):
        shape = (a-u, u)
        num, den = q**u, one
        for i, row in enumerate(shape):
            for j in range(row):
                hook = row-j + sum(length > j for length in shape[i+1:])
                num = num * bracket(m+j-i)
                den = den * bracket(hook)
        return num.exquo(den)

    def gl2(a, c, b):
        return sum((C(a,u)*C(c,v)
                    for u in range(a//2+1) for v in range(c//2+1)
                    if 0 <= b-u-v <= min(a-2*u, c-2*v)), zero)

    weights = []
    for p in range(r+1):
        # q^(mr) times the Theorem 5.1 cell product divided by (1-q)^n.
        w = (-1)**p * q**(m*p-p*(p+1)//2)
        for i in range(1, p+1):
            w = w * bracket(i) * bracket(r-i+1)
        for i in range(p+1, r+1):
            w = w * bracket(n-2*p if i == p+1 else i-p-1)
            w = w * bracket(m+i-p-1)

        # Check sign and Laurent shift against the unsimplified cells at q=2.
        z = Fraction(2)
        Q = z**(-m)
        raw = z**(m*r)/(1-z)**n
        for i in range(1, r+1):
            for j in (1, 2):
                if i <= p:
                    raw *= 1-Q**(2-j)*z**(r-i+1)
                elif (i,j) == (p+1,1):
                    raw *= 1-z**(n-2*p)
                else:
                    raw *= Q**(j-1)-z**(i-p-1)
        assert raw == sum(int(c)*2**d for (d,), c in w.items())
        weights.append(w)

    totals = [0, 0, 0]  # positive coefficients, negative coefficients, internal zeros
    print(f"r={r}, m={m}, normalization=q^{3*m*r} J/(q-1)^{n}")
    print("b  first last  positive negative internal_zeros  first_coeff last_coeff")
    for b in range(2, r+1):
        terms = []
        for p, w in enumerate(weights):
            a, c = n-p, p
            schur = monomial(a,c,b) - monomial(a,c,b-1)
            assert schur == gl2(a,c,b), (r,b,p)
            terms.append(w*schur)
        F = sum(terms, zero)
        entries = sorted((d, int(v)) for (d,), v in F.items() if v)
        if not entries:
            print(b, "zero polynomial")
            continue
        lo, hi = entries[0][0], entries[-1][0]
        assert 0 <= lo <= hi <= 3*r*m+r*(r-1)-n
        neg = [(d,v) for d,v in entries if v < 0]
        pos, holes = len(entries)-len(neg), hi-lo+1-len(entries)
        totals = [x+y for x,y in zip(totals, (pos, len(neg), holes))]
        print(b, lo, hi, pos, len(neg), holes, entries[0][1], entries[-1][1])
        if neg:
            d, v = neg[0]
            print("WITNESS:", (r,r), -m, (2,)*b+(1,)*(n-2*b),
                  "degree", d, "coefficient", v,
                  "signed contributions in p order",
                  [int(t.get((d,),0)) for t in terms])
        elif b == r:
            for d in range(hi+1):
                vals = [int(t.get((d,),0)) for t in terms]
                if any(v < 0 for v in vals):
                    print("First degree with a negative summand at b=r:",
                          d, "p contributions", vals, "sum", sum(vals))
                    break
    print("Totals (positive, negative, internal zeros):", totals)

for r in (7, 8, 9):
    experiment(r)
```
