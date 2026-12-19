```python
from itertools import product
from math import comb, lcm, prod
import sympy as sp

t = sp.symbols("t")
types = [(1, 1, 1), (2, 1), (3,)]
sizes = [1, 3, 2]
signs = [1, -1, 1]

def seed_count(k, cycles):
    # At w, put r=(k-w)/2. The slice of kS is x=b*(1,1,1)-y,
    # where 0<=b<=r, all y_i>=0 and sum(y)=r. Thus 3b=r+sum(x).
    total = 0
    for v in product(range(-k, k+1), repeat=len(cycles)):
        sx = sum(a*b for a, b in zip(v, cycles))
        upper_w = min(k, k-sx, k+2*sx-6*max(0, *v))
        total += max(0, upper_w+k+1)
    return total

seed = []
for cycles in types:
    p, d = lcm(*cycles), len(cycles)+1
    # Orbit averages of vertices have denominator dividing p. Hence the
    # fixed count on each residue has degree <=d, and (1-t^p)^(d+1)
    # times its full series has degree strictly below p*(d+1).
    n = p*(d+1)
    counts = [seed_count(k, cycles) for k in range(n)]
    num = sum(t**k * sum((-1)**i * comb(d+1, i) * counts[k-p*i]
                         for i in range(k//p+1)) for k in range(n))
    det = (1-t)**2 * prod(1-t**a for a in cycles)
    q = sp.Poly(sp.cancel(det*num/(1-t**p)**(d+1)), t, domain=sp.ZZ)
    seed.append(q.as_expr())
    print("S cycle type", cycles, "fixed counts", counts, "numerator", q.as_expr())

join = {}
for i, sign in enumerate(signs):
    for r in (0, 1):  # z^0, or any of the four nonidentity powers
        cycles = (1,)*5 if r == 0 else (5,)
        db = prod(1-t**a for a in cycles)
        # A quotient-lattice class has a unique integral representative y
        # with min(y)=0. It is in kB iff sum(y)<=k. Subtract tuples with
        # all entries positive, and permit slack k-sum(y).
        eb = sp.cancel((1-t**5)/((1-t)*db))
        ep = eb + 2*t*sp.diff(eb, t) if sign == 1 else eb
        prism = sp.Poly(sp.cancel((1-sign*t)*db*ep), t, domain=sp.ZZ)
        # Separate homogeneous lattice summands: both the fixed-point
        # series and the determinants multiply.
        join[i, r] = sp.expand(seed[i]*prism.as_expr())
        print("prism", types[i], r, "numerator", prism.as_expr())

for name, char in [("trivial", (1,1,1)), ("sign", (1,-1,1)),
                   ("standard", (2,0,-1))]:
    for label, weight in [("trivial", 4), ("each nontrivial", -1)]:
        # Fourier sum over the four nonidentity powers of z is 4 or -1.
        mult = sp.Poly(sum(s*c*(join[i,0] + weight*join[i,1])
                           for i, (s,c) in enumerate(zip(sizes,char)))/30,
                       t, domain=sp.ZZ)
        coeffs = [mult.nth(k) for k in range(10)]
        assert mult.degree() <= 9 and all(a >= 0 for a in coeffs)
        print("join multiplicities", name, "x", label, "degrees 0..9:", coeffs)

for r in (0, 1):
    volume = [join[i,r].subs(t,1) for i in range(3)]
    print("volume at (s,z^r), r =", r, ":", volume)
slice_sign = sum(s*c*join[i,1].subs(t,1)
                 for i,(s,c) in enumerate(zip(sizes,signs)))/6
print("sign multiplicity required on the C5-fixed set:", slice_sign)
```
